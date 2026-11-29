//! The shape pre-pass of a generic call (FND-INFER-SHAPES,
//! docs/bidirectional-inference.md section 2).
//!
//! Before the arguments of a generic call are checked, the ones whose type is
//! known without checking them are unified with their declared types in a
//! call-nest [`Solver`]:
//!
//! - numeric literals, which are soft (decision I3);
//! - locals;
//! - generic constructors and tuples of those.
//!
//! A type variable is fixed only when every argument whose declared type
//! mentions it was shaped, and all of them agree exactly. Any other outcome,
//! including any failure, leaves the call to the ordinary path. A program the
//! checker accepted before therefore keeps its types: today a variable fixed
//! only by such arguments is either the same exact type, or a "cannot infer".
use super::itype::{Head, IType, Numeric, Shapes, Solver};
use super::*;

struct Interner<'t, 'a> {
    types: &'t mut crate::runtime_types::Types<'a>,
    span: Span,
}

impl Shapes for Interner<'_, '_> {
    fn decompose(&self, ty: Type) -> Option<(Head, Vec<Type>)> {
        match ty {
            Type::Vec(p) => Some((Head::Vec, vec![self.types.pointees[p]])),
            Type::Box(p) => Some((Head::Box, vec![self.types.pointees[p]])),
            Type::Enum(id) => {
                let layout = &self.types.enums[id];
                if layout.tuple {
                    return Some((
                        Head::Tuple(layout.arguments.len()),
                        layout.arguments.clone(),
                    ));
                }
                let plain = !layout.structural
                    && layout.definition != usize::MAX
                    && layout.consts.is_empty()
                    && layout.lifetimes.is_empty()
                    && layout.array.is_none()
                    && layout.dynamic_array.is_none();
                plain.then(|| (Head::Nominal(layout.definition), layout.arguments.clone()))
            }
            Type::Fn(id) | Type::Once(id) => {
                let function = &self.types.function_types[id];
                let mut parts = function.parameters.clone();
                parts.push(function.result);
                Some((Head::Arrow(function.parameters.len()), parts))
            }
            _ => None,
        }
    }
    fn compose(&mut self, head: Head, arguments: Vec<Type>) -> Option<Type> {
        match (head, arguments.as_slice()) {
            (Head::Vec, [element]) => Some(Type::Vec(self.types.pointer(*element))),
            (Head::Box, [element]) => Some(Type::Box(self.types.pointer(*element))),
            (Head::Tuple(_), _) => self.types.tuple(arguments, self.span).ok(),
            (Head::Nominal(id), _) => self
                .types
                .instantiate(id, arguments, vec![], vec![], self.span)
                .ok()
                .map(Type::Enum),
            _ => None,
        }
    }
}

/// Types a shaped variable may be fixed to: the ones `unify` itself binds.
fn bindable(ty: Type) -> bool {
    ty != Type::Never && !matches!(ty, Type::Ref(_) | Type::RefMut(_)) && !ty.is_view()
}

impl Checker<'_, '_> {
    /// Fix the unsolved `type_vars` of a generic call that its shaped
    /// arguments determine (see the module comment).
    pub(super) fn shape_arguments(
        &mut self,
        pairs: &[(&ast::Type, &ast::Expr)],
        type_vars: &[BindingId],
        subst: &mut crate::runtime_types::Subst,
        span: Span,
    ) {
        let open = type_vars
            .iter()
            .copied()
            .filter(|var| !subst.types.contains_key(var))
            .collect::<Vec<_>>();
        if open.is_empty() {
            return;
        }
        let mut solver = Solver::default();
        let vars = open
            .iter()
            .map(|&var| (var, solver.fresh()))
            .collect::<BTreeMap<_, _>>();
        let mut mentioned = BTreeSet::new();
        let mut blocked = BTreeSet::new();
        for (declared, value) in pairs {
            let (declared, _) = split_grade(declared);
            let mentions = open
                .iter()
                .copied()
                .filter(|var| {
                    type_references_any_binder(self.resolution, declared, &BTreeSet::from([*var]))
                })
                .collect::<Vec<_>>();
            if mentions.is_empty() {
                continue;
            }
            mentioned.extend(mentions.iter().copied());
            let pattern = self.pattern_shape(declared, &vars, subst);
            let shape = pattern
                .is_some()
                .then(|| self.value_shape(value, &mut solver))
                .flatten();
            let (Some(pattern), Some(shape)) = (pattern, shape) else {
                blocked.extend(mentions);
                continue;
            };
            let interner = Interner {
                types: self.types,
                span,
            };
            if solver.unify(&pattern, &shape, &interner).is_err() {
                return;
            }
        }
        let mut fixed = Vec::new();
        for var in open {
            let ty = &vars[&var];
            if blocked.contains(&var) || !mentioned.contains(&var) || solver.has_free(ty) {
                continue;
            }
            let mut interner = Interner {
                types: self.types,
                span,
            };
            // A variable bound to an arrow is not rebuilt here (its row and
            // kind are not known); it stays with the ordinary path.
            let Ok(ty) = solver.zonk(ty, &mut interner) else {
                continue;
            };
            if !bindable(ty) {
                continue;
            }
            let Ok(full) = self.types.full(ty, span) else {
                return;
            };
            fixed.push((var, full));
        }
        subst.types.extend(fixed);
    }

    /// A declared parameter type as an [`IType`] over the call's open
    /// variables, when it is built only from them, `Vec`, `Box`, tuples and
    /// generic data. `None` for anything else.
    fn pattern_shape(
        &mut self,
        pattern: &ast::Type,
        vars: &BTreeMap<BindingId, IType>,
        subst: &crate::runtime_types::Subst,
    ) -> Option<IType> {
        let open = vars.keys().copied().collect::<BTreeSet<_>>();
        if !type_references_any_binder(self.resolution, pattern, &open) {
            return self.types.ty_in(pattern, subst).ok().map(IType::Known);
        }
        match &pattern.kind {
            ast::TypeKind::Named { path, arguments } => {
                let id = self.resolution.reference(pattern.span)?;
                if arguments
                    .iter()
                    .any(|argument| matches!(argument.kind, ast::TypeKind::Lifetime(_)))
                {
                    return None;
                }
                if let Some(var) = vars.get(&id) {
                    // `T::Item` is a projection, not `T`.
                    return (path.len() == 1 && arguments.is_empty()).then(|| var.clone());
                }
                let binding = &self.resolution.bindings[id];
                let head = match (binding.kind, binding.name.as_str()) {
                    (BindingKind::Builtin, "Vec") => Head::Vec,
                    (BindingKind::Builtin, "Box") => Head::Box,
                    (BindingKind::Data, _)
                        if self
                            .types
                            .generic_kinds(id)
                            .iter()
                            .all(|is_const| !is_const) =>
                    {
                        Head::Nominal(id)
                    }
                    _ => return None,
                };
                let items = arguments
                    .iter()
                    .map(|argument| self.pattern_shape(argument, vars, subst))
                    .collect::<Option<Vec<_>>>()?;
                Some(IType::App(head, items))
            }
            ast::TypeKind::Tuple(items) => {
                let items = items
                    .iter()
                    .map(|item| self.pattern_shape(item, vars, subst))
                    .collect::<Option<Vec<_>>>()?;
                Some(IType::App(Head::Tuple(items.len()), items))
            }
            // FND-INFER-LAMBDAS: an arrow's parameters and result; its row,
            // grades and callable kind stay with the ordinary path.
            ast::TypeKind::Function {
                lifetimes,
                parameters,
                result,
                ..
            } if lifetimes.is_empty() => {
                let mut parts = parameters
                    .iter()
                    .map(|parameter| self.pattern_shape(split_grade(&parameter.ty).0, vars, subst))
                    .collect::<Option<Vec<_>>>()?;
                parts.push(self.pattern_shape(split_grade(result).0, vars, subst)?);
                Some(IType::App(Head::Arrow(parameters.len()), parts))
            }
            _ => None,
        }
    }

    /// The type of an argument known without checking it, or `None`.
    fn value_shape(&mut self, value: &ast::Expr, solver: &mut Solver) -> Option<IType> {
        match &value.kind {
            ast::ExprKind::Integer(_) => Some(solver.literal(Numeric::Int)),
            ast::ExprKind::Float(_) => Some(solver.literal(Numeric::Float)),
            ast::ExprKind::Unary {
                op: crate::lexer::Kind::Minus,
                operand,
                ..
            } if matches!(
                operand.kind,
                ast::ExprKind::Integer(_) | ast::ExprKind::Float(_)
            ) =>
            {
                self.value_shape(operand, solver)
            }
            ast::ExprKind::Bool(_) => Some(IType::Known(Type::Bool)),
            ast::ExprKind::Name(_) => {
                let id = self.resolution.reference(value.span)?;
                let slot = *self.slots.get(&id)?;
                let ty = self.locals[slot].ty;
                if !bindable(ty) {
                    return None;
                }
                self.types.full(ty, value.span).ok().map(IType::Known)
            }
            ast::ExprKind::Tuple(items) if items.len() >= 2 => {
                let items = items
                    .iter()
                    .map(|item| self.value_shape(item, solver))
                    .collect::<Option<Vec<_>>>()?;
                Some(IType::App(Head::Tuple(items.len()), items))
            }
            // FND-INFER-LAMBDAS: a lambda's written parameter and result
            // types, and a fresh variable for each one it omits. A graded
            // parameter is left to the ordinary path.
            ast::ExprKind::Lambda(lambda) => {
                let mut annotated = |ty: &ast::Type, solver: &mut Solver| -> Option<IType> {
                    let (ty, grade) = split_grade(ty);
                    if grade.is_some() {
                        return None;
                    }
                    if matches!(ty.kind, ast::TypeKind::Infer) {
                        return Some(solver.fresh());
                    }
                    let ty = self.ty(ty).ok()?;
                    self.types.full(ty, value.span).ok().map(IType::Known)
                };
                let mut parts = Vec::new();
                for parameter in &lambda.parameters {
                    parts.push(annotated(&parameter.ty, solver)?);
                }
                parts.push(annotated(&lambda.result, solver)?);
                Some(IType::App(Head::Arrow(lambda.parameters.len()), parts))
            }
            ast::ExprKind::Call { callee, arguments } => {
                if let Some(name) = self.builtin_callee(callee) {
                    return self.builtin_shape(&name, arguments, value.span, solver);
                }
                let (id, explicit) = self.constructor_target(callee)?;
                explicit.is_empty().then_some(())?;
                self.constructor_shape(id, arguments, value.span, solver)
            }
            _ => {
                let (id, explicit) = self.constructor_target(value)?;
                explicit.is_empty().then_some(())?;
                self.constructor_shape(id, &[], value.span, solver)
            }
        }
    }

    /// The name of a builtin callee written without `::<..>`.
    fn builtin_callee(&self, callee: &ast::Expr) -> Option<String> {
        let id = self.resolution.reference(callee.span)?;
        let binding = &self.resolution.bindings[id];
        (binding.kind == BindingKind::Builtin).then(|| binding.name.clone())
    }

    /// FND-INFER-BUILTINS: the declared generic signatures of the element-
    /// generic builtins, as shapes:
    ///
    /// ```text
    /// Vec.new<T>() -> Vec<T>          Vec.with_capacity<T>(i64) -> Vec<T>
    /// Vec.push<T>(Vec<T>, T) -> Vec<T>    Box.new<T>(T) -> Box<T>
    /// ```
    ///
    /// The receiver of `Vec.push` is shaped only when it is itself one of
    /// these calls or a local; a borrowed receiver (`&mut Vec<T>`) is not
    /// shaped.
    fn builtin_shape(
        &mut self,
        name: &str,
        arguments: &[ast::Expr],
        span: Span,
        solver: &mut Solver,
    ) -> Option<IType> {
        match (name, arguments) {
            ("Vec.new", []) | ("Vec.with_capacity", [_]) => {
                Some(IType::App(Head::Vec, vec![solver.fresh()]))
            }
            ("Box.new", [payload]) => {
                let payload = self.value_shape(payload, solver)?;
                Some(IType::App(Head::Box, vec![payload]))
            }
            ("Vec.push", [receiver, value]) => {
                let element = solver.fresh();
                let vector = IType::App(Head::Vec, vec![element.clone()]);
                let receiver = self.value_shape(receiver, solver)?;
                let value = self.value_shape(value, solver)?;
                let interner = Interner {
                    types: self.types,
                    span,
                };
                solver.unify(&vector, &receiver, &interner).ok()?;
                solver.unify(&element, &value, &interner).ok()?;
                Some(vector)
            }
            _ => None,
        }
    }

    /// The type a `Vec.push(receiver, value)` receiver is checked against
    /// when the receiver is `Vec.new()` or `Vec.with_capacity(n)`, which
    /// cannot type themselves: from the expected result and the value.
    /// `None` leaves the receiver to the ordinary path.
    pub(super) fn push_receiver(
        &mut self,
        arguments: &[ast::Expr],
        expected: Option<Type>,
        span: Span,
    ) -> Option<Type> {
        let [receiver, _] = arguments else {
            return None;
        };
        let ast::ExprKind::Call { callee, .. } = &receiver.kind else {
            return None;
        };
        if !matches!(
            self.builtin_callee(callee).as_deref(),
            Some("Vec.new" | "Vec.with_capacity")
        ) {
            return None;
        }
        let mut solver = Solver::default();
        let shape = self.builtin_shape("Vec.push", arguments, span, &mut solver)?;
        if let Some(expected) = expected.filter(|ty| matches!(ty, Type::Vec(_))) {
            let interner = Interner {
                types: self.types,
                span,
            };
            solver
                .unify(&shape, &IType::Known(expected), &interner)
                .ok()?;
        }
        if solver.has_free(&shape) {
            return None;
        }
        let mut interner = Interner {
            types: self.types,
            span,
        };
        solver.zonk(&shape, &mut interner).ok()
    }

    /// `Enum.Variant(payload..)` as `App(Enum, fresh variables)`, with each
    /// payload unified with its declared field type.
    fn constructor_shape(
        &mut self,
        constructor: BindingId,
        payload: &[ast::Expr],
        span: Span,
        solver: &mut Solver,
    ) -> Option<IType> {
        let (owner, tag) = self.types.owner(constructor);
        let (binders, fields) = self.types.variant_payload(owner, tag)?;
        if fields.len() != payload.len() {
            return None;
        }
        if binders.is_empty() {
            return self
                .types
                .instantiate(owner, vec![], vec![], vec![], span)
                .ok()
                .map(|id| IType::Known(Type::Enum(id)));
        }
        let locals = binders
            .iter()
            .map(|&binder| (binder, solver.fresh()))
            .collect::<BTreeMap<_, _>>();
        let empty = crate::runtime_types::Subst::default();
        for (field, value) in fields.iter().zip(payload) {
            let pattern = self.pattern_shape(field, &locals, &empty)?;
            let shape = self.value_shape(value, solver)?;
            let interner = Interner {
                types: self.types,
                span,
            };
            solver.unify(&pattern, &shape, &interner).ok()?;
        }
        Some(IType::App(
            Head::Nominal(owner),
            binders
                .iter()
                .map(|binder| locals[binder].clone())
                .collect(),
        ))
    }
}
