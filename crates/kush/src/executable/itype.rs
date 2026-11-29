//! Unification variables for one call nest (FND-INFER-TERMS,
//! docs/bidirectional-inference.md section 2).
//!
//! An [`IType`] is a type that may still have holes. Variables live in one
//! [`Solver`] for one call nest, and are solved before any `Type` is interned:
//! the checked tree never holds a variable. The solver knows nothing about
//! layouts: [`Shapes`] takes interned types apart and builds them again.
use super::Type;
use crate::resolve::BindingId;

/// The constructor of an [`IType::App`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Head {
    Vec,
    Box,
    /// A tuple of this many items.
    Tuple(usize),
    /// A callable of this many parameters: its arguments are the parameter
    /// types, then the result (FND-INFER-LAMBDAS). Effect rows, grades and
    /// the callable kind stay with the ordinary checker, so an arrow is never
    /// built back into a `Type` here.
    Arrow(usize),
    /// A record or enum declaration, applied to its type arguments.
    Nominal(BindingId),
}

/// A unification variable of a [`Solver`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Var(u32);

/// What a numeric literal may become.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Numeric {
    Int,
    Float,
}

impl Numeric {
    fn admits(self, ty: Type) -> bool {
        match self {
            Numeric::Int => matches!(ty, Type::I64 | Type::Int(_)),
            Numeric::Float => matches!(ty, Type::Float(_)),
        }
    }
    fn default_type(self) -> Type {
        match self {
            Numeric::Int => Type::I64,
            Numeric::Float => Type::Float(crate::float::FloatKind::F64),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum IType {
    /// A whole checked type.
    Known(Type),
    Var(Var),
    App(Head, Vec<IType>),
}

/// Takes interned types apart and builds them again.
pub(crate) trait Shapes {
    /// The head and type arguments of `ty`, when it has one of the heads.
    fn decompose(&self, ty: Type) -> Option<(Head, Vec<Type>)>;
    /// The interned type of `head` applied to `arguments`, or `None` when it
    /// is not a well-formed type.
    fn compose(&mut self, head: Head, arguments: Vec<Type>) -> Option<Type>;
}

/// Why a unification or a solution failed. Types are as far as they were
/// solved when it happened.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Failure {
    /// Two different constructors or types.
    Mismatch(IType, IType),
    /// A variable would contain itself: a recursive type.
    Occurs(Var),
    /// A numeric literal met a type that is not of its kind.
    Literal(Numeric, IType),
    /// A variable nothing constrains.
    Unsolved(Var),
    /// `compose` refused a head and its arguments.
    Ill(Head),
    /// The step budget ran out: never acceptance.
    Budget,
}

#[derive(Debug, Clone)]
enum Slot {
    Free,
    Literal(Numeric),
    Link(Var),
    Bound(IType),
}

/// Steps per call nest: every unification and zonk node is one step.
pub(crate) const STEPS: usize = 100_000;

#[derive(Debug)]
pub(crate) struct Solver {
    slots: Vec<Slot>,
    steps: usize,
}

impl Default for Solver {
    fn default() -> Self {
        Self::with_budget(STEPS)
    }
}

impl Solver {
    pub(crate) fn with_budget(steps: usize) -> Self {
        Solver {
            slots: Vec::new(),
            steps,
        }
    }
    fn push(&mut self, slot: Slot) -> Var {
        let var = Var(u32::try_from(self.slots.len()).expect("variable count"));
        self.slots.push(slot);
        var
    }
    /// A variable nothing constrains yet.
    pub(crate) fn fresh(&mut self) -> IType {
        IType::Var(self.push(Slot::Free))
    }
    /// The variable of a numeric literal: it takes the type its other
    /// constraints give, and its default (`i64`, `f64`) when none does
    /// (decision I3).
    pub(crate) fn literal(&mut self, numeric: Numeric) -> IType {
        IType::Var(self.push(Slot::Literal(numeric)))
    }
    fn step(&mut self) -> Result<(), Failure> {
        self.steps = self.steps.checked_sub(1).ok_or(Failure::Budget)?;
        Ok(())
    }
    /// The representative of `var`'s class.
    fn find(&self, mut var: Var) -> Var {
        while let Slot::Link(next) = self.slots[var.0 as usize] {
            var = next;
        }
        var
    }
    /// `ty` with its outermost bound variable replaced, repeatedly.
    fn shallow(&self, ty: &IType) -> IType {
        let mut ty = ty.clone();
        while let IType::Var(var) = ty {
            let root = self.find(var);
            match &self.slots[root.0 as usize] {
                Slot::Bound(bound) => ty = bound.clone(),
                _ => return IType::Var(root),
            }
        }
        ty
    }
    /// `ty` with every bound variable replaced, for diagnostics.
    pub(crate) fn resolve(&self, ty: &IType) -> IType {
        match self.shallow(ty) {
            IType::App(head, items) => {
                IType::App(head, items.iter().map(|item| self.resolve(item)).collect())
            }
            other => other,
        }
    }
    fn occurs(&self, var: Var, ty: &IType) -> bool {
        match self.shallow(ty) {
            IType::Var(other) => other == var,
            IType::App(_, items) => items.iter().any(|item| self.occurs(var, item)),
            IType::Known(_) => false,
        }
    }
    fn bind(&mut self, var: Var, ty: IType) -> Result<(), Failure> {
        if self.occurs(var, &ty) {
            return Err(Failure::Occurs(var));
        }
        self.slots[var.0 as usize] = Slot::Bound(ty);
        Ok(())
    }
    /// Make `left` and `right` the same type.
    pub(crate) fn unify(
        &mut self,
        left: &IType,
        right: &IType,
        shapes: &impl Shapes,
    ) -> Result<(), Failure> {
        self.step()?;
        let (left, right) = (self.shallow(left), self.shallow(right));
        match (&left, &right) {
            (IType::Var(a), IType::Var(b)) if a == b => Ok(()),
            (IType::Var(a), IType::Var(b)) => {
                let (a, b) = (*a, *b);
                match (&self.slots[a.0 as usize], &self.slots[b.0 as usize]) {
                    (Slot::Literal(x), Slot::Literal(y)) if x != y => {
                        Err(Failure::Literal(*x, right.clone()))
                    }
                    // Keep the literal as the representative.
                    (Slot::Free, _) => {
                        self.slots[a.0 as usize] = Slot::Link(b);
                        Ok(())
                    }
                    _ => {
                        self.slots[b.0 as usize] = Slot::Link(a);
                        Ok(())
                    }
                }
            }
            (IType::Var(var), other) | (other, IType::Var(var)) => {
                let var = *var;
                if let Slot::Literal(numeric) = self.slots[var.0 as usize] {
                    match other {
                        IType::Known(ty) if numeric.admits(*ty) => {}
                        _ => return Err(Failure::Literal(numeric, other.clone())),
                    }
                }
                self.bind(var, other.clone())
            }
            (IType::Known(a), IType::Known(b)) => {
                if a == b {
                    Ok(())
                } else {
                    Err(Failure::Mismatch(left.clone(), right.clone()))
                }
            }
            (IType::App(h, xs), IType::App(g, ys)) => {
                if h != g || xs.len() != ys.len() {
                    return Err(Failure::Mismatch(self.resolve(&left), self.resolve(&right)));
                }
                for (x, y) in xs.iter().zip(ys) {
                    self.unify(x, y, shapes)?;
                }
                Ok(())
            }
            (IType::Known(ty), IType::App(head, items))
            | (IType::App(head, items), IType::Known(ty)) => match shapes.decompose(*ty) {
                Some((h, arguments)) if h == *head && arguments.len() == items.len() => {
                    for (argument, item) in arguments.into_iter().zip(items) {
                        self.unify(&IType::Known(argument), item, shapes)?;
                    }
                    Ok(())
                }
                _ => Err(Failure::Mismatch(self.resolve(&left), self.resolve(&right))),
            },
        }
    }
    /// Whether `ty` has a free variable left. Literals are not free: they
    /// default.
    pub(crate) fn has_free(&self, ty: &IType) -> bool {
        match self.shallow(ty) {
            IType::Var(var) => matches!(self.slots[var.0 as usize], Slot::Free),
            IType::App(_, items) => items.iter().any(|item| self.has_free(item)),
            IType::Known(_) => false,
        }
    }
    /// The whole type `ty` stands for. A literal with no other constraint
    /// takes its default here, and keeps it from then on.
    pub(crate) fn zonk(&mut self, ty: &IType, shapes: &mut impl Shapes) -> Result<Type, Failure> {
        self.step()?;
        match self.shallow(ty) {
            IType::Known(ty) => Ok(ty),
            IType::Var(var) => match self.slots[var.0 as usize] {
                Slot::Literal(numeric) => {
                    let ty = numeric.default_type();
                    self.slots[var.0 as usize] = Slot::Bound(IType::Known(ty));
                    Ok(ty)
                }
                _ => Err(Failure::Unsolved(var)),
            },
            IType::App(head, items) => {
                let mut arguments = Vec::with_capacity(items.len());
                for item in &items {
                    arguments.push(self.zonk(item, shapes)?);
                }
                shapes.compose(head, arguments).ok_or(Failure::Ill(head))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Vec<i64>` is `Vec(0)` and `Vec<bool>` is `Vec(1)`; `Vec<Vec<i64>>`
    /// is `Vec(2)`.
    struct Fake;
    const TABLE: [(Type, Type); 3] = [
        (Type::Vec(0), Type::I64),
        (Type::Vec(1), Type::Bool),
        (Type::Vec(2), Type::Vec(0)),
    ];
    impl Shapes for Fake {
        fn decompose(&self, ty: Type) -> Option<(Head, Vec<Type>)> {
            TABLE
                .iter()
                .find(|(vector, _)| *vector == ty)
                .map(|(_, element)| (Head::Vec, vec![*element]))
        }
        fn compose(&mut self, head: Head, arguments: Vec<Type>) -> Option<Type> {
            match (head, arguments.as_slice()) {
                (Head::Vec, [element]) => TABLE
                    .iter()
                    .find(|(_, e)| e == element)
                    .map(|(vector, _)| *vector),
                (Head::Tuple(2), [Type::I64, Type::Bool]) => Some(Type::Unit),
                _ => None,
            }
        }
    }
    fn vec(item: IType) -> IType {
        IType::App(Head::Vec, vec![item])
    }
    fn known(ty: Type) -> IType {
        IType::Known(ty)
    }

    #[test]
    fn a_hole_is_solved_from_a_known_type() {
        let mut solver = Solver::default();
        let hole = solver.fresh();
        solver
            .unify(&vec(hole.clone()), &known(Type::Vec(0)), &Fake)
            .unwrap();
        assert_eq!(solver.zonk(&hole, &mut Fake), Ok(Type::I64));
        assert_eq!(solver.zonk(&vec(hole), &mut Fake), Ok(Type::Vec(0)));
    }

    #[test]
    fn nested_holes_are_solved_through_two_heads() {
        let mut solver = Solver::default();
        let hole = solver.fresh();
        solver
            .unify(&vec(vec(hole.clone())), &known(Type::Vec(2)), &Fake)
            .unwrap();
        assert_eq!(solver.zonk(&hole, &mut Fake), Ok(Type::I64));
    }

    #[test]
    fn variables_share_a_solution() {
        // first(Opt.None, d) with d: Vec<bool>: T is the hole and the
        // second argument's type.
        let mut solver = Solver::default();
        let (t, hole) = (solver.fresh(), solver.fresh());
        solver.unify(&t, &hole, &Fake).unwrap();
        solver.unify(&t, &known(Type::Vec(1)), &Fake).unwrap();
        assert_eq!(solver.zonk(&hole, &mut Fake), Ok(Type::Vec(1)));
    }

    #[test]
    fn a_literal_is_soft_in_either_order() {
        for literal_first in [true, false] {
            let mut solver = Solver::default();
            let (t, literal) = (solver.fresh(), solver.literal(Numeric::Int));
            let byte = known(Type::Int(crate::int::IntKind::U8));
            if literal_first {
                solver.unify(&t, &literal, &Fake).unwrap();
                solver.unify(&t, &byte, &Fake).unwrap();
            } else {
                solver.unify(&t, &byte, &Fake).unwrap();
                solver.unify(&t, &literal, &Fake).unwrap();
            }
            assert_eq!(
                solver.zonk(&literal, &mut Fake),
                Ok(Type::Int(crate::int::IntKind::U8))
            );
            assert_eq!(
                solver.zonk(&t, &mut Fake),
                Ok(Type::Int(crate::int::IntKind::U8))
            );
        }
    }

    #[test]
    fn an_unconstrained_literal_defaults() {
        let mut solver = Solver::default();
        let (t, int, float) = (
            solver.fresh(),
            solver.literal(Numeric::Int),
            solver.literal(Numeric::Float),
        );
        solver.unify(&t, &int, &Fake).unwrap();
        assert!(!solver.has_free(&t));
        assert_eq!(solver.zonk(&t, &mut Fake), Ok(Type::I64));
        assert_eq!(
            solver.zonk(&float, &mut Fake),
            Ok(Type::Float(crate::float::FloatKind::F64))
        );
        // Once defaulted, it stays i64.
        assert!(solver.unify(&int, &known(Type::Bool), &Fake).is_err());
    }

    #[test]
    fn a_literal_rejects_other_kinds() {
        let mut solver = Solver::default();
        let (int, float) = (solver.literal(Numeric::Int), solver.literal(Numeric::Float));
        assert!(matches!(
            solver.unify(&int, &known(Type::Bool), &Fake),
            Err(Failure::Literal(Numeric::Int, _))
        ));
        assert!(matches!(
            solver.unify(&int, &float, &Fake),
            Err(Failure::Literal(Numeric::Int, _))
        ));
        assert!(matches!(
            solver.unify(&int, &vec(known(Type::I64)), &Fake),
            Err(Failure::Literal(..))
        ));
    }

    #[test]
    fn heads_and_types_must_agree() {
        let mut solver = Solver::default();
        let hole = solver.fresh();
        for (a, b) in [
            (Head::Tuple(2), Head::Tuple(3)),
            (Head::Nominal(1), Head::Nominal(2)),
        ] {
            assert!(matches!(
                solver.unify(
                    &IType::App(a, vec![hole.clone()]),
                    &IType::App(b, vec![hole.clone()]),
                    &Fake
                ),
                Err(Failure::Mismatch(..))
            ));
        }
        assert!(matches!(
            solver.unify(&vec(hole.clone()), &known(Type::Bool), &Fake),
            Err(Failure::Mismatch(..))
        ));
        assert!(matches!(
            solver.unify(
                &vec(hole.clone()),
                &IType::App(Head::Box, vec![hole.clone()]),
                &Fake
            ),
            Err(Failure::Mismatch(..))
        ));
        assert!(matches!(
            solver.unify(&known(Type::I64), &known(Type::Bool), &Fake),
            Err(Failure::Mismatch(..))
        ));
    }

    #[test]
    fn a_recursive_type_is_rejected() {
        let mut solver = Solver::default();
        let hole = solver.fresh();
        assert_eq!(
            solver.unify(&hole, &vec(hole.clone()), &Fake),
            Err(Failure::Occurs(match hole {
                IType::Var(var) => var,
                _ => unreachable!(),
            }))
        );
    }

    #[test]
    fn unsolved_and_ill_formed_types_are_failures() {
        let mut solver = Solver::default();
        let hole = solver.fresh();
        assert!(solver.has_free(&vec(hole.clone())));
        assert!(matches!(
            solver.zonk(&hole, &mut Fake),
            Err(Failure::Unsolved(_))
        ));
        let pair = IType::App(Head::Tuple(2), vec![known(Type::Bool), known(Type::I64)]);
        assert_eq!(
            solver.zonk(&pair, &mut Fake),
            Err(Failure::Ill(Head::Tuple(2)))
        );
        let fine = IType::App(Head::Tuple(2), vec![known(Type::I64), known(Type::Bool)]);
        assert_eq!(solver.zonk(&fine, &mut Fake), Ok(Type::Unit));
    }

    #[test]
    fn the_budget_bounds_the_work() {
        let mut solver = Solver::with_budget(3);
        let mut deep = known(Type::I64);
        let mut other = solver.fresh();
        for _ in 0..10 {
            deep = vec(deep);
            other = vec(other);
        }
        assert_eq!(solver.unify(&deep, &other, &Fake), Err(Failure::Budget));
    }
}
