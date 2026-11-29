//! The loan-set borrow checker (FND-BORROWCK-LOANS, docs/reference-types.md
//! section 5), on the check MIR of [`super::build::build_check`].
//!
//! - **Origins.** Each local that can hold a borrow has an origin: the set of
//!   loans it may hold. A forward dataflow computes it at every point:
//!   - a loan statement gives its destination the new loan, plus the loans
//!     of the reference its path goes through;
//!   - any other assignment carries its operands' loans, a whole local
//!     replacing its origin and a part of one adding to it;
//!   - a call's result takes the loans of the arguments whose lifetimes reach
//!     the result in the callee's signature, or of every borrowing argument
//!     when the callee has none;
//!   - a parameter starts with a placeholder loan for the caller's storage.
//! - **Liveness.** A loan is live where a live local's origin holds it. It
//!   counts as exclusive only while some live holder has an exclusive
//!   reference type: an exclusive loan held only through shared references
//!   acts shared (BORROW-EXCL-VIEW-READ).
//! - **Conflicts.**
//!   - a read conflicts with a live exclusive loan on overlapping storage;
//!   - a write, move, drop or exclusive borrow conflicts with any live
//!     loan on it;
//!   - storage that ends under a live loan is an error;
//!   - so is a returned loan of local storage;
//!   - so is a loan of a suspendable body's local that is live across one
//!     of its suspension points.
//!
//! - **Writes through a reference** add what they store to every local the
//!   reference may point into, and to the reference itself.
//!
//! Since FND-BORROWCK-SWITCH it decides: it runs on every program the tree
//! checker accepted, and its rejection is a compile error. The tree
//! checker's loan rules still run, except the R3 relaxations, until
//! FND-REF-CLEANUP deletes them.
use super::drop_flags::rvalue_operands;
use super::*;
use crate::executable::{Pointee, RefKind};
use std::collections::{BTreeMap, BTreeSet};

/// A loan: one of the body's loan statements, or a parameter's placeholder.
type LoanId = usize;

/// The origins at one point, indexed by local (and by `Checker::activated`
/// for the activated loans). Only the locals that can hold a borrow have a
/// set; the others read as empty, and writes to them are dropped, so a large
/// body's many scalar temporaries cost nothing per block.
///
/// A record local can also have one set per field (`parts`), when its value
/// was built field by field, copied, or structurally coerced. A field read
/// then carries only that field's loans, so a coercion that drops a field
/// releases its loans. The whole set stays the union of the parts, and any
/// other change to it drops them.
#[derive(Clone)]
struct State<'s> {
    slot: &'s [usize],
    sets: Vec<BTreeSet<LoanId>>,
    parts: BTreeMap<LocalId, Vec<BTreeSet<LoanId>>>,
}

/// `State::slot` of a local that holds no borrow.
const NO_SLOT: usize = usize::MAX;
static EMPTY: BTreeSet<LoanId> = BTreeSet::new();

impl std::ops::Index<LocalId> for State<'_> {
    type Output = BTreeSet<LoanId>;
    fn index(&self, local: LocalId) -> &BTreeSet<LoanId> {
        match self.slot[local] {
            NO_SLOT => &EMPTY,
            slot => &self.sets[slot],
        }
    }
}

impl std::ops::IndexMut<LocalId> for State<'_> {
    fn index_mut(&mut self, local: LocalId) -> &mut BTreeSet<LoanId> {
        self.parts.remove(&local);
        match self.slot[local] {
            // The last set is a sink for writes to a local without a slot.
            NO_SLOT => {
                let sink = self.sets.len() - 1;
                self.sets[sink].clear();
                &mut self.sets[sink]
            }
            slot => &mut self.sets[slot],
        }
    }
}

struct Checker<'a> {
    program: &'a Executable,
    body: &'a Body,
    info: &'a CheckInfo,
    /// The body's loans by id; placeholders follow, one per parameter.
    loans: Vec<((BlockId, usize), Loan)>,
    loan_at: BTreeMap<(BlockId, usize), LoanId>,
    placeholders: usize,
    borrowing: Vec<bool>,
    /// The loans each local is assigned by a loan statement.
    created_by: BTreeMap<LocalId, BTreeSet<LoanId>>,
    /// Each local's set in a [`State`], then the activated loans' set.
    slot: Vec<usize>,
    /// The implicit loans a statement takes: a closure's address captures,
    /// and reborrows by copying an exclusive reference.
    captures_at: BTreeMap<(BlockId, usize), Vec<LoanId>>,
    /// The address-capture loans among them: closures may share a scalar
    /// cell, so these never conflict with each other.
    cells: BTreeSet<LoanId>,
    /// Temporaries moved back into a local (`v = move _t`): a call whose
    /// result is one replaces that local, for diagnostics.
    moved_back: BTreeMap<LocalId, LocalId>,
    /// The loans seen lent to a spawned task so far, for diagnostics.
    lent_loans: std::cell::RefCell<BTreeSet<LoanId>>,
    /// Temporaries assigned once from a copy of a reference, and the local
    /// each finally copies: using one is an access through that local.
    aliases: BTreeMap<LocalId, LocalId>,
    /// The loan each loan was taken through, when its path was rewritten
    /// through that loan's temporary: a loan never conflicts with these.
    parent_of: Vec<Option<LoanId>>,
    /// Each loan's element-place identity (`CheckInfo::index_places`).
    element: Vec<Option<usize>>,
    /// The element places the function's facts prove at distinct indices
    /// (`Function::index_relations`).
    relations: BTreeSet<(usize, usize)>,
}

fn loan_at_destination(
    body: &Body,
    loan_at: &BTreeMap<(BlockId, usize), LoanId>,
) -> BTreeMap<LocalId, BTreeSet<LoanId>> {
    let mut out: BTreeMap<LocalId, BTreeSet<LoanId>> = BTreeMap::new();
    for ((block, index), loan) in loan_at {
        if let Some(statement) = body.blocks[*block].statements.get(*index) {
            let StatementKind::Assign(place, _) = &statement.kind;
            out.entry(place.local).or_default().insert(*loan);
        }
    }
    out
}

/// Why a function's loans are rejected: the access, where it is, and the
/// loan it conflicts with.
pub(crate) struct Rejection {
    /// In check-MIR terms (`_N` locals, `bbN[i]` positions), for tests.
    pub reason: String,
    /// In source terms, for the diagnostic.
    pub message: String,
    pub span: Span,
    loan: Option<LoanId>,
}

impl Rejection {
    fn new(reason: String, message: impl Into<String>) -> Self {
        Rejection {
            reason,
            message: message.into(),
            span: Span::default(),
            loan: None,
        }
    }

    fn at(mut self, name: &str, span: Span) -> Self {
        self.reason = format!("fn {name}: {}", self.reason);
        if self.span == Span::default() {
            self.span = span;
        }
        self
    }
}

/// Root each loan's path at the storage it names, not at the builder's
/// temporaries: a temporary assigned once from a copy of a reference
/// (`_5 = copy view`) names what the reference names, and one assigned once
/// by a loan (an element address, an autoref) names that loan's place, so
/// `_6.*` with `_6 = element _5[i]` is `view.*[i]`. Two borrows of one
/// element through different copies then overlap.
fn canonical_paths(
    body: &Body,
    loans: &mut [((BlockId, usize), Loan)],
    created: &BTreeMap<LocalId, BTreeSet<LoanId>>,
    element: &mut [Option<usize>],
    parent_of: &mut [Option<LoanId>],
) -> BTreeMap<LocalId, LocalId> {
    let mut assigned = vec![0usize; body.locals.len()];
    let mut copy_of = BTreeMap::new();
    for data in &body.blocks {
        for statement in &data.statements {
            let StatementKind::Assign(place, rvalue) = &statement.kind;
            if place.deref || place.field.is_some() {
                continue;
            }
            assigned[place.local] += 1;
            if let Rvalue::Use(Operand::Copy(source) | Operand::Move(source)) = rvalue
                && !source.deref
                && source.field.is_none()
                && matches!(body.locals[source.local].ty, Type::Ref(..))
            {
                copy_of.insert(place.local, source.local);
            }
        }
        if let TerminatorKind::Call { destination, .. } = &data.terminator.kind {
            assigned[*destination] += 1;
        }
    }
    let once = |local: LocalId| body.locals[local].temporary && assigned[local] == 1;
    // Each rewrite moves a path to an earlier-assigned local, so this ends;
    // the bound guards against a cycle in malformed MIR.
    for _ in 0..body.locals.len().max(1) {
        let mut changed = false;
        for id in 0..loans.len() {
            let path = loans[id].1.path.clone();
            if !once(path.local) {
                continue;
            }
            let rewritten = if let Some(source) = copy_of.get(&path.local) {
                Some(BorrowPath {
                    local: *source,
                    steps: path.steps.clone(),
                })
            } else if path.steps.first() == Some(&PathStep::Deref)
                && let Some(parents) = created.get(&path.local)
                && let [parent] = parents.iter().collect::<Vec<_>>().as_slice()
                && **parent != id
            {
                let mut parent_path = loans[**parent].1.path.clone();
                parent_path.steps.extend(path.steps[1..].iter().cloned());
                // A reference to an element is that element.
                if element[id].is_none() {
                    element[id] = element[**parent];
                }
                parent_of[id] = Some(**parent);
                Some(parent_path)
            } else {
                None
            };
            if let Some(rewritten) = rewritten
                && rewritten != path
            {
                loans[id].1.path = rewritten;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // The copies, each resolved to the local it finally names.
    let mut aliases = BTreeMap::new();
    for (&copy, &source) in &copy_of {
        if !once(copy) {
            continue;
        }
        let mut root = source;
        for _ in 0..body.locals.len() {
            match copy_of.get(&root) {
                Some(next) if once(root) => root = *next,
                _ => break,
            }
        }
        aliases.insert(copy, root);
    }
    aliases
}

/// Check one function's check MIR.
pub(crate) fn check(program: &Executable, index: usize) -> Result<(), String> {
    let (body, info) = super::build::build_check(program, index)?;
    let mut checker = Checker::new(program, &body, &info);
    checker.relations = program.functions[index].index_relations.clone();
    checker.run().map_err(|rejection| rejection.reason)
}

/// Check one function as the deciding borrow checker (FND-BORROWCK-SWITCH):
/// a rejection is a compile error at the conflicting access, with a note
/// where the loan was taken.
pub(crate) fn decide(program: &Executable, index: usize) -> Result<(), crate::Diagnostic> {
    let function = &program.functions[index];
    let (body, info) = super::build::build_check(program, index).map_err(|reason| {
        crate::Diagnostic::new(
            function.span,
            format!(
                "internal error: the check MIR of fn {} does not build: {reason}",
                function.name
            ),
        )
    })?;
    let mut checker = Checker::new(program, &body, &info);
    checker.relations = function.index_relations.clone();
    let Err(rejection) = checker.run() else {
        return Ok(());
    };
    let mut diagnostic = crate::Diagnostic::new(rejection.span, rejection.message);
    if let Some(loan) = rejection.loan
        && let Some(((block, index), _)) = checker.loans.get(loan)
        && let Some(statement) = body.blocks[*block].statements.get(*index)
    {
        diagnostic = diagnostic.with_note(statement.span, "the loan is taken here");
    }
    Err(diagnostic)
}

fn holds_borrow(program: &Executable, ty: Type, seen: &mut Vec<Type>) -> bool {
    if seen.contains(&ty) {
        return false;
    }
    seen.push(ty);
    let result = match ty {
        Type::Ref(..) => true,
        // A callable may capture borrows.
        Type::Fn(_) | Type::Once(_) | Type::Multi(_) => true,
        Type::Annotated(p, _)
        | Type::Box(p)
        | Type::ArenaBox(p)
        | Type::Vec(p)
        | Type::AllocBox(p)
        | Type::AllocVec(p)
        | Type::Task(p)
        | Type::Thread(p) => holds_borrow(program, program.pointees[p], seen),
        Type::Enum(id) | Type::Variants(id, _) => program.enums[id]
            .variants
            .iter()
            .flat_map(|variant| variant.fields.iter())
            .any(|field| holds_borrow(program, *field, seen)),
        Type::Union(id) => program.unions[id]
            .members
            .iter()
            .any(|member| holds_borrow(program, *member, seen)),
        _ => false,
    };
    seen.pop();
    result
}

/// Whether a holder of this type can use a loan exclusively.
fn exclusive_holder(program: &Executable, ty: Type) -> bool {
    match ty {
        Type::Ref(RefKind::Exclusive, _) => true,
        Type::Ref(RefKind::Shared, _) => false,
        Type::Enum(id) | Type::Variants(id, _) => program.enums[id].mutable_borrow,
        // A callable or container: conservatively exclusive.
        _ => true,
    }
}

/// The lifetime names of a type's outer reference and record arguments.
fn lifetimes_of(program: &Executable, ty: Type, outer: Option<&String>) -> BTreeSet<String> {
    let mut names = outer.cloned().into_iter().collect::<BTreeSet<_>>();
    if let Some(id) = ty.layout() {
        names.extend(program.enums[id].lifetimes.iter().cloned());
    }
    if let Type::Ref(_, Pointee::Value(p)) = ty
        && let Some(id) = program.pointees[p].layout()
    {
        names.extend(program.enums[id].lifetimes.iter().cloned());
    }
    names
}

/// Whether two paths of one local can name overlapping storage.
fn overlaps(left: &[PathStep], right: &[PathStep]) -> bool {
    for (a, b) in left.iter().zip(right) {
        match (a, b) {
            (
                PathStep::Field { offset, words },
                PathStep::Field {
                    offset: other,
                    words: other_words,
                },
            ) => {
                if offset + words <= *other || other + other_words <= *offset {
                    return false;
                }
            }
            (PathStep::ConstIndex(x), PathStep::ConstIndex(y)) if x != y => return false,
            // Ranges always overlap here. The two sides of one
            // `Slice.split_at_mut` are a sibling group instead
            // (`CheckInfo::siblings`): an operand that names the same local
            // twice may hold different values at the two borrows.
            (PathStep::Deref, PathStep::Deref) => {}
            _ => return true,
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq)]
enum Access {
    Read,
    Write,
}

impl<'a> Checker<'a> {
    fn new(program: &'a Executable, body: &'a Body, info: &'a CheckInfo) -> Self {
        let mut loans = info
            .loans
            .iter()
            .map(|(position, loan)| (*position, loan.clone()))
            .collect::<Vec<_>>();
        let loan_at = loans
            .iter()
            .enumerate()
            .map(|(id, (position, _))| (*position, id))
            .collect::<BTreeMap<_, _>>();
        // `&mut v[..]` borrows `v` through an autoref temporary typed `&Vec`:
        // an exclusive loan taken through a temporary's reference makes the
        // loan that created the temporary exclusive too.
        let created = loan_at_destination(body, &loan_at);
        let mut changed = true;
        while changed {
            changed = false;
            for id in 0..loans.len() {
                let path = &loans[id].1.path;
                if loans[id].1.borrow != Borrow::Exclusive
                    || path.steps.first() != Some(&PathStep::Deref)
                    || !body.locals[path.local].temporary
                {
                    continue;
                }
                for parent in created.get(&path.local).into_iter().flatten() {
                    if loans[*parent].1.borrow != Borrow::Exclusive {
                        loans[*parent].1.borrow = Borrow::Exclusive;
                        changed = true;
                    }
                }
            }
        }
        let mut element = loans
            .iter()
            .map(|(position, _)| info.index_places.get(position).copied())
            .collect::<Vec<_>>();
        let mut parent_of = vec![None; loans.len()];
        let aliases = canonical_paths(body, &mut loans, &created, &mut element, &mut parent_of);
        // A closure's address captures (call-scoped scalar captures) are
        // loans of their locals, exclusive when the closure writes them.
        let mut captures_at: BTreeMap<(BlockId, usize), Vec<LoanId>> = BTreeMap::new();
        let mut cells = BTreeSet::new();
        // A copy of an exclusive reference kept in a source local or a
        // closure is a reborrow of what it points to (`let q = &*p` is a
        // copy of `p`).
        let reborrow = |operand: &Operand| match operand {
            Operand::Copy(source) | Operand::Move(source)
                if !source.deref
                    && source.field.is_none()
                    && matches!(
                        body.locals[source.local].ty,
                        Type::Ref(RefKind::Exclusive, _)
                    ) =>
            {
                Some(source.local)
            }
            _ => None,
        };
        for (block, data) in body.blocks.iter().enumerate() {
            for (index, statement) in data.statements.iter().enumerate() {
                let StatementKind::Assign(place, rvalue) = &statement.kind;
                let copied = match rvalue {
                    Rvalue::Use(operand)
                        if !place.deref
                            && place.field.is_none()
                            && !aliases.contains_key(&place.local) =>
                    {
                        reborrow(operand).map(|source| {
                            let shared = matches!(
                                body.locals[place.local].ty,
                                Type::Ref(RefKind::Shared, _)
                            );
                            vec![(source, shared)]
                        })
                    }
                    Rvalue::FnValue { captures, .. } => Some(
                        captures
                            .iter()
                            .filter_map(|capture| match capture {
                                Capture::Value(operand) => reborrow(operand),
                                Capture::Address(_) => None,
                            })
                            .map(|source| (source, false))
                            .collect(),
                    ),
                    _ => None,
                };
                for (source, shared) in copied.into_iter().flatten() {
                    captures_at
                        .entry((block, index))
                        .or_default()
                        .push(loans.len());
                    loans.push((
                        (block, index),
                        Loan {
                            borrow: if shared {
                                Borrow::Shared
                            } else {
                                Borrow::Exclusive
                            },
                            path: BorrowPath {
                                local: source,
                                steps: vec![PathStep::Deref],
                            },
                        },
                    ));
                    element.push(None);
                    parent_of.push(None);
                }
                let Rvalue::FnValue { function, captures } = rvalue else {
                    continue;
                };
                for (position, capture) in captures.iter().enumerate() {
                    let Capture::Address(local) = capture else {
                        continue;
                    };
                    let writes = program
                        .functions
                        .get(*function)
                        .and_then(|callee| callee.capture_writes.get(position))
                        .copied()
                        .unwrap_or(true);
                    captures_at
                        .entry((block, index))
                        .or_default()
                        .push(loans.len());
                    cells.insert(loans.len());
                    loans.push((
                        (block, index),
                        Loan {
                            borrow: if writes {
                                Borrow::Exclusive
                            } else {
                                Borrow::Shared
                            },
                            path: BorrowPath {
                                local: *local,
                                steps: Vec::new(),
                            },
                        },
                    ));
                    element.push(None);
                    parent_of.push(None);
                }
            }
        }
        // A loan's destination holds it whatever its type: an element
        // address is carried in a word-typed temporary.
        let borrowing = body
            .locals
            .iter()
            .enumerate()
            .map(|(local, decl)| {
                created.contains_key(&local) || holds_borrow(program, decl.ty, &mut Vec::new())
            })
            .collect::<Vec<_>>();
        let mut slots = 0;
        let mut slot = borrowing
            .iter()
            .map(|holds| {
                if *holds {
                    slots += 1;
                    slots - 1
                } else {
                    NO_SLOT
                }
            })
            .collect::<Vec<_>>();
        // The activated loans, then the loans lent to spawned tasks.
        slot.push(slots);
        slot.push(slots + 1);
        let moved_back = body
            .blocks
            .iter()
            .flat_map(|data| &data.statements)
            .filter_map(|statement| {
                let StatementKind::Assign(place, Rvalue::Use(Operand::Move(source))) =
                    &statement.kind
                else {
                    return None;
                };
                (!place.deref
                    && place.field.is_none()
                    && !source.deref
                    && source.field.is_none()
                    && body.locals[source.local].temporary)
                    .then_some((source.local, place.local))
            })
            .collect();
        Checker {
            captures_at,
            cells,
            moved_back,
            lent_loans: Default::default(),
            program,
            body,
            info,
            created_by: created,
            aliases,
            element,
            parent_of,
            relations: BTreeSet::new(),
            placeholders: loans.len(),
            loans,
            loan_at,
            borrowing,
            slot,
        }
    }

    /// A state with no loans: a set per borrowing local, the activated
    /// loans, and the sink.
    fn empty_state(&self) -> State<'_> {
        // ... the lent loans' set is the last slot; then the sink.
        let sets = self.slot.last().map_or(0, |lent| lent + 2);
        State {
            slot: &self.slot,
            sets: vec![BTreeSet::new(); sets],
            parts: BTreeMap::new(),
        }
    }

    /// The word range of each field of a one-variant record type.
    fn record_fields(&self, ty: Type) -> Option<Vec<(usize, usize)>> {
        let id = ty.layout()?;
        let record = &self.program.enums[id];
        let [variant] = record.variants.as_slice() else {
            return None;
        };
        let mut offset = record.tag_words();
        Some(
            variant
                .fields
                .iter()
                .map(|field| {
                    let words = self.program.width(*field);
                    offset += words;
                    (offset - words, words)
                })
                .collect(),
        )
    }

    /// The per-field loans an assignment of `rvalue` gives a record local
    /// of type `ty`, when they are known.
    fn rvalue_parts(
        &self,
        state: &State,
        rvalue: &Rvalue,
        ty: Type,
    ) -> Option<Vec<BTreeSet<LoanId>>> {
        let fields = self.record_fields(ty)?;
        let whole = |operand: &Operand| match operand {
            Operand::Copy(place) | Operand::Move(place)
                if !place.deref && place.field.is_none() =>
            {
                Some(place.local)
            }
            _ => None,
        };
        match rvalue {
            Rvalue::Aggregate(_, 0, operands) if operands.len() == fields.len() => Some(
                operands
                    .iter()
                    .map(|operand| self.carried(state, operand))
                    .collect(),
            ),
            Rvalue::Use(operand) => {
                let source = whole(operand)?;
                (self.body.locals[source].ty == ty)
                    .then(|| state.parts.get(&source).cloned())
                    .flatten()
            }
            Rvalue::Coerce(operand, index) => {
                let source = state.parts.get(&whole(operand)?)?;
                let (_, crate::executable::Coercion::Struct { kept, .. }) =
                    self.body.coercions.0.get(*index)?
                else {
                    return None;
                };
                let mut out = vec![BTreeSet::new(); fields.len()];
                for (target, source_field, _) in kept {
                    *out.get_mut(*target)? = source.get(*source_field)?.clone();
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Whether `ancestor` is a loan `loan` was taken through.
    fn is_ancestor(&self, ancestor: LoanId, loan: LoanId) -> bool {
        let mut current = self.parent_of.get(loan).copied().flatten();
        for _ in 0..self.parent_of.len() {
            match current {
                Some(parent) if parent == ancestor => return true,
                Some(parent) => current = self.parent_of[parent],
                None => return false,
            }
        }
        false
    }

    /// Whether two loans borrow elements the facts prove distinct.
    fn distinct_elements(&self, left: LoanId, right: LoanId) -> bool {
        match (
            self.element.get(left).copied().flatten(),
            self.element.get(right).copied().flatten(),
        ) {
            (Some(a), Some(b)) => a != b && self.relations.contains(&(a.min(b), a.max(b))),
            _ => false,
        }
    }

    fn is_placeholder(&self, loan: LoanId) -> bool {
        loan >= self.placeholders
    }

    fn successors(&self, block: BlockId) -> Vec<BlockId> {
        let data = &self.body.blocks[block];
        let mut out = match &data.terminator.kind {
            TerminatorKind::Goto(next) => vec![*next],
            TerminatorKind::Switch {
                targets, otherwise, ..
            } => targets
                .iter()
                .map(|(_, target)| *target)
                .chain(std::iter::once(*otherwise))
                .collect(),
            TerminatorKind::Call { next, unwind, .. }
            | TerminatorKind::Drop { next, unwind, .. } => {
                std::iter::once(*next).chain(*unwind).collect()
            }
            TerminatorKind::Panic { unwind } => unwind.iter().copied().collect(),
            _ => Vec::new(),
        };
        out.extend(data.unwind);
        out.retain(|target| *target < self.body.blocks.len());
        out
    }

    /// The loans an operand's value may carry.
    fn carried(&self, state: &State, operand: &Operand) -> BTreeSet<LoanId> {
        match operand {
            // A part read out of a value (`(*r).x`) carries loans only when
            // the part itself can hold a borrow.
            Operand::Copy(place) | Operand::Move(place) => match place.field {
                Some(field) if !holds_borrow(self.program, field.ty, &mut Vec::new()) => {
                    BTreeSet::new()
                }
                // A field of a record whose fields' loans are known carries
                // the loans of the fields it overlaps.
                Some(field)
                    if !place.deref
                        && let Some(parts) = state.parts.get(&place.local)
                        && let Some(fields) =
                            self.record_fields(self.body.locals[place.local].ty)
                        && fields.len() == parts.len() =>
                {
                    let end = field.offset + self.program.width(field.ty);
                    fields
                        .iter()
                        .zip(parts)
                        .filter(|((start, words), _)| *start < end && field.offset < start + words)
                        .flat_map(|(_, loans)| loans.iter().copied())
                        .collect()
                }
                // A value read through a reference is a copy of what the
                // referent holds: it carries the referent's loans, not the
                // reference's own borrow of it.
                _ if place.deref => {
                    let mut loans = state[place.local].clone();
                    if let Some(own) = self.created_by.get(&place.local) {
                        loans.retain(|loan| !own.contains(loan));
                    }
                    loans
                }
                _ => state[place.local].clone(),
            },
            Operand::Constant(..) => BTreeSet::new(),
        }
    }

    /// The loans a call's result may carry.
    fn call_result(
        &self,
        state: &State,
        callee: &Callee,
        args: &[Operand],
        destination: LocalId,
    ) -> BTreeSet<LoanId> {
        let mut out = BTreeSet::new();
        // A cleared vector holds no elements, so no loans; a compiled
        // artifact's entry address is code, not a borrow of the artifact
        // (`Code.call(&owner, ..)` returns only what the code returns).
        if let Callee::Builtin { index, .. } = callee
            && let Some(
                crate::executable::Target::Vec(
                    crate::executable::VecOp::Clear | crate::executable::VecOp::ClearBorrowed,
                    _,
                )
                | crate::executable::Target::StageEntry(_),
            ) = self.body.builtins.0.get(*index)
        {
            return out;
        }
        // A builtin that returns a reference returns one it read from a
        // receiver; one that returns a container or record may store a
        // borrow argument in it. A dispatched method call (`dyn`, union) is
        // user code with any signature: every argument may reach its result.
        let dispatch = matches!(
            callee,
            Callee::Builtin { index, .. } if matches!(
                self.body.builtins.0.get(*index),
                Some(
                    crate::executable::Target::DynCall { .. }
                        | crate::executable::Target::UnionBorrowCall { .. }
                )
            )
        );
        let stores = dispatch || !matches!(self.body.locals[destination].ty, Type::Ref(..));
        if let Callee::Indirect(function) = callee {
            out.extend(self.carried(state, function));
        }
        let related = match callee {
            Callee::Function(index) => {
                let function = &self.program.functions[*index];
                let result = lifetimes_of(
                    self.program,
                    function.result,
                    function.result_lifetime.as_ref(),
                );
                (!result.is_empty()).then(|| {
                    (0..args.len())
                        .map(|position| {
                            let ty = function
                                .locals
                                .get(position)
                                .map_or(Type::Unit, |local| local.ty);
                            let names = lifetimes_of(
                                self.program,
                                ty,
                                function
                                    .parameter_lifetimes
                                    .get(position)
                                    .and_then(Option::as_ref),
                            );
                            // An unnamed borrowing parameter may reach the result.
                            names.is_empty()
                                || names.iter().any(|name| {
                                    result.iter().any(|target| {
                                        name == target
                                            || function
                                                .lifetime_bounds
                                                .contains(&(name.clone(), target.clone()))
                                    })
                                })
                        })
                        .collect::<Vec<_>>()
                })
            }
            _ => None,
        };
        for (position, arg) in args.iter().enumerate() {
            if related
                .as_ref()
                .is_none_or(|related| related.get(position).copied().unwrap_or(true))
            {
                let mut carried = self.carried(state, arg);
                // The argument's own borrow of a container (`&v`) reaches
                // the result only when the result may borrow the container
                // itself: never for a builtin, whose borrowed result is an
                // element it read (`Vec.get(&v, i)` on a `Vec<&P>`), and for
                // a function only through a named parameter lifetime that
                // reaches a named result. The loans the container holds
                // always may.
                let own_flows = match callee {
                    // A container result may store a borrow argument
                    // (`Vec.push(v, &x)`, `Box.new(&p)`), but not a
                    // reference to a container of borrows, which is a
                    // receiver it reads.
                    Callee::Builtin { .. } if dispatch => true,
                    Callee::Builtin { .. } => {
                        stores
                            && !Self::operand_local(arg).is_some_and(|local| {
                                match self.body.locals[local].ty {
                                    Type::Ref(_, Pointee::Value(p) | Pointee::Elements(p)) => {
                                        holds_borrow(
                                            self.program,
                                            self.program.pointees[p],
                                            &mut Vec::new(),
                                        )
                                    }
                                    _ => false,
                                }
                            })
                    }
                    Callee::Function(index) => {
                        let function = &self.program.functions[*index];
                        let result = lifetimes_of(
                            self.program,
                            function.result,
                            function.result_lifetime.as_ref(),
                        );
                        result.is_empty()
                            || function
                                .parameter_lifetimes
                                .get(position)
                                .cloned()
                                .flatten()
                                .is_some_and(|name| {
                                    result.contains(&name)
                                        || result.iter().any(|target| {
                                            function
                                                .lifetime_bounds
                                                .contains(&(name.clone(), target.clone()))
                                        })
                                })
                    }
                    _ => true,
                };
                if !own_flows
                    && let Some(local) = Self::operand_local(arg)
                    && let Some(own) = self.created_by.get(&local)
                {
                    carried.retain(|loan| !own.contains(loan));
                }
                out.extend(carried);
            }
        }
        out
    }

    fn transfer_statement(
        &self,
        position: (BlockId, usize),
        statement: &Statement,
        state: &mut State,
    ) {
        let StatementKind::Assign(place, rvalue) = &statement.kind;
        // Two-phase borrows: an exclusive loan acts shared until a value
        // carrying it is used; deriving another loan from it is not a use.
        if !self.loan_at.contains_key(&position) {
            let used = rvalue_operands(rvalue)
                .iter()
                .flat_map(|operand| self.carried(state, operand))
                .collect::<Vec<_>>();
            state[self.activated()].extend(used);
        }
        // Only a loan the builder puts in a temporary (an argument's autoref)
        // is two-phase; one bound to a source local is active at once, and
        // so is every loan the bound value carries (`let v = &mut a[..]`
        // derives the view from an autoref temporary).
        if let Some(&loan) = self.loan_at.get(&position)
            && !self.body.locals[place.local].temporary
        {
            let mut carried = rvalue_operands(rvalue)
                .iter()
                .flat_map(|operand| self.carried(state, operand))
                .collect::<Vec<_>>();
            // A reborrow `&*p` also binds what `p` reaches.
            carried.extend(state[self.loans[loan].1.path.local].iter().copied());
            carried.push(loan);
            let activated = self.activated();
            state[activated].extend(carried);
        }
        // `Box.set(&mut b, v)` replaces the payload: the box now holds exactly
        // the new payload's loans (a replaced leaf's loan is released).
        if let Rvalue::Alloc(AllocOp::BoxWrite, operands) = rvalue
            && let [target, value] = operands.as_slice()
            && let Some(local) = Self::operand_local(target)
        {
            let payload = self.carried(state, value);
            let boxes = self
                .created_by
                .get(&local)
                .into_iter()
                .flatten()
                .map(|loan| &self.loans[*loan].1.path)
                .filter(|path| path.steps.is_empty())
                .map(|path| path.local)
                .collect::<Vec<_>>();
            if boxes.is_empty() {
                // A box inside a record, or behind another reference: what
                // holds it may now hold the payload's loans too.
                for referent in self.referents(state, local) {
                    state[referent].extend(payload.iter().copied());
                }
                if let Some(&root) = self.aliases.get(&local) {
                    state[root].extend(payload.iter().copied());
                }
                state[local].extend(payload.iter().copied());
            }
            for owner in boxes {
                state[owner] = payload.clone();
            }
        }
        // A spawned task keeps what its closure carries until the scope
        // joins it.
        if let Rvalue::Task(crate::mir::TaskOp::Spawn { .. }, operands) = rvalue {
            let lent = operands
                .iter()
                .flat_map(|operand| self.carried(state, operand))
                .collect::<Vec<_>>();
            let slot = self.lent();
            state[slot].extend(lent);
        }
        let captured = self.captures_at.get(&position);
        if let Some(captured) = captured {
            let activated = self.activated();
            state[activated].extend(captured.iter().copied());
        }
        if !self.borrowing[place.local] {
            return;
        }
        let mut incoming = if let Some(&loan) = self.loan_at.get(&position) {
            let path = &self.loans[loan].1.path;
            let mut origin = BTreeSet::from([loan]);
            // The reference also reaches the loans its referent holds (a
            // reborrow's parent, or a borrowed vector's elements).
            origin.extend(state[path.local].iter().copied());
            // A view or element of a reference value inherits its loans.
            for operand in rvalue_operands(rvalue) {
                origin.extend(self.carried(state, &operand));
            }
            origin
        } else {
            rvalue_operands(rvalue)
                .iter()
                .flat_map(|operand| self.carried(state, operand))
                .collect()
        };
        incoming.extend(captured.into_iter().flatten().copied());
        // A write through a reference stores into its referent: every local
        // the reference may point into now also holds what was written.
        if place.deref {
            for referent in self.referents(state, place.local) {
                state[referent].extend(incoming.iter().copied());
            }
            // Through a copy temporary, the copied reference sees it too.
            if let Some(&root) = self.aliases.get(&place.local) {
                state[root].extend(incoming.iter().copied());
            }
        }
        if place.deref || place.field.is_some() {
            state[place.local].extend(incoming);
        } else if !self.loan_at.contains_key(&position)
            && let Some(parts) = self.rvalue_parts(state, rvalue, self.body.locals[place.local].ty)
        {
            // A coercion's result holds only the loans of the fields it
            // keeps.
            state[place.local] = parts.iter().flatten().copied().collect();
            state.parts.insert(place.local, parts);
        } else {
            state[place.local] = incoming;
        }
    }

    /// The locals a reference may point into: the roots of its loans that
    /// can hold a borrow themselves.
    fn referents(&self, state: &State, reference: LocalId) -> BTreeSet<LocalId> {
        state[reference]
            .iter()
            .filter(|loan| !self.is_placeholder(**loan))
            .map(|loan| self.loans[*loan].1.path.local)
            .filter(|root| self.borrowing[*root])
            .collect()
    }

    /// The arguments a call may store borrows through: exclusive references
    /// whose referent can hold one (`Slice.set(view, i, &x)` on `&mut [&T]`,
    /// `f(&mut holder, &x)`).
    fn written_arguments(&self, args: &[Operand]) -> Vec<LocalId> {
        args.iter()
            .filter_map(|arg| match arg {
                Operand::Copy(place) | Operand::Move(place)
                    if !place.deref && place.field.is_none() =>
                {
                    Some(place.local)
                }
                _ => None,
            })
            .filter(|local| match self.body.locals[*local].ty {
                Type::Ref(RefKind::Exclusive, Pointee::Value(p) | Pointee::Elements(p)) => {
                    holds_borrow(self.program, self.program.pointees[p], &mut Vec::new())
                }
                _ => false,
            })
            .collect()
    }

    /// A returned loan of the body's own storage (not through a reference).
    fn is_local_loan(&self, loan: LoanId) -> bool {
        !self.is_placeholder(loan) && !self.loans[loan].1.path.steps.contains(&PathStep::Deref)
    }

    fn transfer_terminator(&self, block: BlockId, state: &mut State) {
        if let TerminatorKind::Call {
            callee,
            args,
            destination,
            ..
        } = &self.body.blocks[block].terminator.kind
        {
            let mut used = args
                .iter()
                .flat_map(|arg| self.carried(state, arg))
                .collect::<Vec<_>>();
            if let Callee::Indirect(function) = callee {
                used.extend(self.carried(state, function));
            }
            for target in self.written_arguments(args) {
                // A function stores another argument's own borrow (`&x`, not
                // what `x` holds) only through a parameter lifetime named in
                // the written parameter's type; a builtin may store it.
                let position_of = |local: LocalId| {
                    args.iter()
                        .position(|arg| Self::operand_local(arg) == Some(local))
                };
                let stores_own = |position: usize| match callee {
                    Callee::Function(index) => {
                        let function = &self.program.functions[*index];
                        let written = position_of(target)
                            .and_then(|at| function.locals.get(at))
                            .map(|local| lifetimes_of(self.program, local.ty, None))
                            .unwrap_or_default();
                        // Unknown lifetimes in the written type (`Vec<&'a T>`)
                        // keep the borrow.
                        written.is_empty()
                            || function
                                .parameter_lifetimes
                                .get(position)
                                .cloned()
                                .flatten()
                                .is_some_and(|name| written.contains(&name))
                    }
                    _ => true,
                };
                let values = args
                    .iter()
                    .enumerate()
                    .filter(|(_, arg)| Self::operand_local(arg) != Some(target))
                    .flat_map(|(position, arg)| {
                        let mut carried = self.carried(state, arg);
                        if !stores_own(position)
                            && let Some(local) = Self::operand_local(arg)
                            && let Some(own) = self.created_by.get(&local)
                        {
                            carried.retain(|loan| !own.contains(loan));
                        }
                        carried
                    })
                    .collect::<BTreeSet<_>>();
                for referent in self.referents(state, target) {
                    state[referent].extend(values.iter().copied());
                }
                state[target].extend(values);
            }
            if self.borrowing[*destination] {
                state[*destination] = self.call_result(state, callee, args, *destination);
            }
            state[self.activated()].extend(used);
        }
    }

    /// The state's extra slot after the locals: the activated loans.
    fn activated(&self) -> usize {
        self.body.locals.len()
    }

    /// The state's slot after the activated loans: loans lent to a spawned
    /// task, live until the function returns (the scope joins its children
    /// after its body).
    fn lent(&self) -> usize {
        self.body.locals.len() + 1
    }

    /// The origins at each block's entry.
    fn origins(&self) -> Vec<State<'_>> {
        let mut entry = vec![self.empty_state(); self.body.blocks.len()];
        if self.body.blocks.is_empty() {
            return entry;
        }
        for parameter in 0..self.body.parameters {
            if self.borrowing[parameter] {
                entry[0][parameter].insert(self.placeholders + parameter);
            }
        }
        // Every reachable block is visited at least once, even one reached
        // with no loans (it may create some), in reverse postorder so a
        // block's predecessors mostly come first.
        let order = self.reverse_postorder();
        let mut position = vec![usize::MAX; self.body.blocks.len()];
        for (index, block) in order.iter().enumerate() {
            position[*block] = index;
        }
        let mut work = (0..order.len()).collect::<BTreeSet<_>>();
        let mut reached = vec![false; self.body.blocks.len()];
        reached[0] = true;
        while let Some(next_position) = work.pop_first() {
            let block = order[next_position];
            let mut state = entry[block].clone();
            for (index, statement) in self.body.blocks[block].statements.iter().enumerate() {
                self.transfer_statement((block, index), statement, &mut state);
            }
            self.transfer_terminator(block, &mut state);
            for next in self.successors(block) {
                let mut changed = false;
                // The sink (the last set) carries nothing.
                let sets = state.sets.len() - 1;
                for (slot, loans) in state.sets[..sets].iter().enumerate() {
                    for loan in loans {
                        changed |= entry[next].sets[slot].insert(*loan);
                    }
                }
                // Per-field loans join field by field; a local whose fields
                // one predecessor does not know keeps only its whole set.
                if !reached[next] {
                    reached[next] = true;
                    entry[next].parts = state.parts.clone();
                    changed = true;
                } else {
                    entry[next]
                        .parts
                        .retain(|local, parts| match state.parts.get(local) {
                            Some(incoming) if incoming.len() == parts.len() => {
                                for (part, loans) in parts.iter_mut().zip(incoming) {
                                    for loan in loans {
                                        changed |= part.insert(*loan);
                                    }
                                }
                                true
                            }
                            _ => {
                                changed = true;
                                false
                            }
                        });
                }
                if changed && position[next] != usize::MAX {
                    work.insert(position[next]);
                }
            }
        }
        entry
    }

    /// The blocks reachable from the entry, in reverse postorder.
    fn reverse_postorder(&self) -> Vec<BlockId> {
        let blocks = self.body.blocks.len();
        let mut seen = vec![false; blocks];
        let mut post = Vec::with_capacity(blocks);
        // An explicit stack of (block, its successors, next successor).
        let mut stack = vec![(0, self.successors(0), 0)];
        seen[0] = true;
        while let Some((block, successors, next)) = stack.last_mut() {
            if let Some(&successor) = successors.get(*next) {
                *next += 1;
                if !seen[successor] {
                    seen[successor] = true;
                    let successors = self.successors(successor);
                    stack.push((successor, successors, 0));
                }
            } else {
                post.push(*block);
                stack.pop();
            }
        }
        post.reverse();
        post
    }

    /// Locals read by an operand.
    fn operand_local(operand: &Operand) -> Option<LocalId> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Some(place.local),
            Operand::Constant(..) => None,
        }
    }

    fn statement_uses(statement: &Statement) -> Vec<LocalId> {
        let StatementKind::Assign(place, rvalue) = &statement.kind;
        let mut uses = rvalue_operands(rvalue)
            .iter()
            .filter_map(Self::operand_local)
            .collect::<Vec<_>>();
        if place.deref || place.field.is_some() {
            uses.push(place.local);
        }
        uses
    }

    fn terminator_uses(kind: &TerminatorKind) -> Vec<LocalId> {
        match kind {
            TerminatorKind::Switch { value, .. } => {
                Self::operand_local(value).into_iter().collect()
            }
            TerminatorKind::Call { callee, args, .. } => {
                let mut uses = args
                    .iter()
                    .filter_map(Self::operand_local)
                    .collect::<Vec<_>>();
                if let Callee::Indirect(function) = callee {
                    uses.extend(Self::operand_local(function));
                }
                uses
            }
            TerminatorKind::Return(value) => Self::operand_local(value).into_iter().collect(),
            _ => Vec::new(),
        }
    }

    /// The locals live after each statement and after each terminator.
    fn liveness(&self) -> Vec<Vec<BTreeSet<LocalId>>> {
        let blocks = self.body.blocks.len();
        let mut live_in = vec![BTreeSet::new(); blocks];
        let mut after = vec![Vec::new(); blocks];
        let mut changed = true;
        while changed {
            changed = false;
            for block in (0..blocks).rev() {
                let data = &self.body.blocks[block];
                let mut live = BTreeSet::new();
                for next in self.successors(block) {
                    live.extend(live_in[next].iter().copied());
                }
                let mut points = vec![BTreeSet::new(); data.statements.len() + 1];
                points[data.statements.len()] = live.clone();
                if let TerminatorKind::Call { destination, .. } = &data.terminator.kind {
                    live.remove(destination);
                }
                // Only a local that can hold a borrow can keep a loan live.
                let holding = |local: &LocalId| self.borrowing[*local];
                let uses = Self::terminator_uses(&data.terminator.kind)
                    .into_iter()
                    .filter(holding);
                // A return reads its value before the frame's storage ends;
                // any other terminator runs after storage ending before it.
                if matches!(data.terminator.kind, TerminatorKind::Return(_)) {
                    self.kill_dead(block, data.statements.len(), &mut live);
                    live.extend(uses);
                } else {
                    live.extend(uses);
                    self.kill_dead(block, data.statements.len(), &mut live);
                }
                for (index, statement) in data.statements.iter().enumerate().rev() {
                    points[index] = live.clone();
                    let StatementKind::Assign(place, _) = &statement.kind;
                    if !place.deref && place.field.is_none() {
                        live.remove(&place.local);
                    }
                    live.extend(Self::statement_uses(statement).into_iter().filter(holding));
                    self.kill_dead(block, index, &mut live);
                }
                if live != live_in[block] {
                    live_in[block] = live;
                    changed = true;
                }
                after[block] = points;
            }
        }
        after
    }

    /// Storage that ends before position `index` is not live there.
    fn kill_dead(&self, block: BlockId, index: usize, live: &mut BTreeSet<LocalId>) {
        if let Some(dead) = self.info.storage_dead.get(&(block, index)) {
            for local in dead {
                live.remove(local);
            }
        }
    }

    /// The loans live at a point, with whether each is used exclusively.
    fn live_loans(&self, state: &State, live: &BTreeSet<LocalId>) -> BTreeMap<LoanId, bool> {
        let mut out: BTreeMap<LoanId, bool> = BTreeMap::new();
        let activated = &state[self.activated()];
        for local in live {
            let exclusive = exclusive_holder(self.program, self.body.locals[*local].ty);
            for loan in &state[*local] {
                if self.is_placeholder(*loan) {
                    continue;
                }
                let created = self.loans[*loan].1.borrow == Borrow::Exclusive;
                *out.entry(*loan).or_default() |= created && exclusive && activated.contains(loan);
            }
        }
        // Loans lent to a spawned task stay live, held by its closure.
        for loan in &state[self.lent()] {
            if !self.is_placeholder(*loan) {
                let created = self.loans[*loan].1.borrow == Borrow::Exclusive;
                *out.entry(*loan).or_default() |= created && activated.contains(loan);
            }
        }
        out
    }

    fn conflict(
        &self,
        live: &BTreeMap<LoanId, bool>,
        local: LocalId,
        steps: &[PathStep],
        access: Access,
        what: &str,
    ) -> Result<(), Rejection> {
        for (loan, exclusive) in live {
            let path = &self.loans[*loan].1.path;
            if path.local != local || !overlaps(&path.steps, steps) {
                continue;
            }
            // A loan through a reference borrows its referent, not the
            // reference's own storage, which may end or be overwritten.
            if steps.is_empty() && path.steps.first() == Some(&PathStep::Deref) {
                continue;
            }
            if access == Access::Write || *exclusive {
                let (position, _) = self.loans[*loan];
                let kind = if *exclusive { "exclusive" } else { "shared" };
                return Err(Rejection {
                    reason: format!(
                        "{what} _{local} while a {kind} loan of it (created at bb{}[{}]) is live",
                        position.0, position.1
                    ),
                    message: self.conflict_message(what, local, steps, *loan, access),
                    span: Span::default(),
                    loan: Some(*loan),
                });
            }
        }
        Ok(())
    }

    /// A storage end under a live loan, worded by what still holds it.
    fn escape(
        &self,
        mut rejection: Rejection,
        state: &State,
        holders: &BTreeSet<LocalId>,
    ) -> Rejection {
        let Some(loan) = rejection.loan else {
            return rejection;
        };
        let holder = holders
            .iter()
            .find(|holder| state[**holder].contains(&loan))
            .map(|holder| &self.body.locals[*holder]);
        rejection.message = match holder {
            Some(local) if local.ty.is_view() => {
                "slice view would outlive the lexical scope of its owner"
            }
            Some(local) if matches!(local.ty, Type::Ref(..)) => {
                "reference escapes the lexical scope of the storage it borrows"
            }
            // The block's own value (a temporary) holds it.
            Some(local) if local.temporary => {
                "borrowed value would outlive the lexical scope of its owner"
            }
            _ if self.lent_loans.borrow().contains(&loan) => {
                "a spawned task may borrow only storage from outside the scope: this borrow was lent to a spawned task, and its storage ends before the scope joins it"
            }
            _ => "borrow escapes the lexical scope of its owner: an outer container was updated with a reference to this block-local value, which would outlive it",
        }
        .into();
        rejection
    }

    /// A conflict in the words the tree checker used for the same access,
    /// which tests and `kush reject` examples match on.
    fn conflict_message(
        &self,
        what: &str,
        local: LocalId,
        steps: &[PathStep],
        loan: LoanId,
        access: Access,
    ) -> String {
        let reference = matches!(self.body.locals[local].ty, Type::Ref(..));
        let lent = if self.lent_loans.borrow().contains(&loan) {
            " (a view lent to a spawned task stays live until the scope ends)"
        } else {
            ""
        };
        if self.cells.contains(&loan) {
            return if what == "writing" {
                "cannot assign to a scalar location while a closure capturing it is live; call the closure first or move this write after its last use".into()
            } else {
                "cannot use a scalar location while a closure that exclusively captures it is live; call the closure first or move this access before its last use".into()
            };
        }
        let through = steps.first() == Some(&PathStep::Deref);
        match what {
            "writing" if through => "cannot write through a reference while a view, element reference, or pattern binding derived from it is live; wait until that borrow's last use".into(),
            "writing" => format!("cannot replace an owner while a slice view or reference borrows it{lent}"),
            "moving" => format!("cannot move an owner while it is borrowed by this call or a slice view{lent}"),
            "dropping" => format!("cannot move or drop an owner or view while a slice view derived from it is live{lent}"),
            "using" | "reading" if reference => format!(
                "cannot use a slice view while a child view derived from it is live{}; use the child, or wait until its last use",
                if lent.is_empty() { " (a view lent to a spawned task stays live until the scope ends)" } else { lent }
            ),
            "reading" => "cannot read an owner while an exclusive '&mut [T]' view of it is live".into(),
            "borrowing" if access == Access::Write => {
                let last = steps.iter().rev().find(|step| **step != PathStep::Deref);
                match last {
                    Some(PathStep::Subrange { .. }) => format!(
                        "cannot create an exclusive '&mut [T]' view while another view of the same owner is live; split siblings require one checked Slice.split_at_mut pair, and independent disjoint ranges are not inferred{lent}"
                    ),
                    Some(PathStep::Index(_) | PathStep::ConstIndex(_) | PathStep::Field { .. }) => format!(
                        "cannot create an exclusive place borrow while an overlapping borrow or view of the same owner is live; use structurally disjoint fields or wait until the previous loan's last use{lent}"
                    ),
                    _ => format!(
                        "cannot create an exclusive '&mut Record' (or '&mut dyn') borrow while another borrow or view of the same owner is live{lent}"
                    ),
                }
            }
            "borrowing" => format!("cannot borrow an owner while an exclusive '&mut [T]' view of it is live{lent}"),
            _ => format!("cannot use this value while a borrow of it is live{lent}"),
        }
    }

    fn place_steps(&self, place: &Place) -> Vec<PathStep> {
        let mut steps = Vec::new();
        if place.deref {
            steps.push(PathStep::Deref);
        }
        if let Some(field) = place.field {
            steps.push(PathStep::Field {
                offset: field.offset,
                words: self.program.width(field.ty),
            });
        }
        steps
    }

    fn operand_access(
        &self,
        live: &BTreeMap<LoanId, bool>,
        operand: &Operand,
    ) -> Result<(), Rejection> {
        let (place, access, what) = match operand {
            Operand::Copy(place) => (place, Access::Read, "reading"),
            Operand::Move(place) => (place, Access::Write, "moving"),
            Operand::Constant(..) => return Ok(()),
        };
        // Using a reference is an access through it, and passing an
        // exclusive one on lets the receiver write through it. A copy
        // temporary is the reference it copies.
        let local = self
            .aliases
            .get(&place.local)
            .copied()
            .unwrap_or(place.local);
        let mut steps = self.place_steps(place);
        let mut access = access;
        let mut what = what;
        if steps.is_empty() && matches!(self.body.locals[local].ty, Type::Ref(..)) {
            steps.push(PathStep::Deref);
            if matches!(self.body.locals[local].ty, Type::Ref(RefKind::Exclusive, _)) {
                access = Access::Write;
                what = "using";
            }
        }
        self.conflict(live, local, &steps, access, what)
    }

    fn run(&self) -> Result<(), Rejection> {
        // Without a loan in the body nothing can conflict: placeholders
        // never do, and neither a result nor a suspension can hold one.
        if self.placeholders == 0 {
            return Ok(());
        }
        // Only an access to a local some loan is taken on can conflict.
        let loaned = self
            .loans
            .iter()
            .map(|(_, loan)| loan.path.local)
            .collect::<BTreeSet<_>>();
        let entry = self.origins();
        let after = self.liveness();
        let name = &self.body.name;
        let note_lent = |state: &State| {
            self.lent_loans
                .borrow_mut()
                .extend(state[self.lent()].iter().copied());
        };
        for (block, data) in self.body.blocks.iter().enumerate() {
            let mut state = entry[block].clone();
            note_lent(&state);
            let first_span = data
                .statements
                .first()
                .map_or(data.terminator.span, |statement| statement.span);
            if let Some(suspension) = self.info.suspends.get(&block) {
                let mut live = after[block].first().cloned().unwrap_or_default();
                if let Some(statement) = data.statements.first() {
                    live.extend(Self::statement_uses(statement));
                }
                let locals = &self.info.suspendables[suspension.body];
                for loan in self.live_loans(&state, &live).keys() {
                    let path = &self.loans[*loan].1.path;
                    if locals.contains(&path.local) && !path.steps.contains(&PathStep::Deref) {
                        let mut rejection = Rejection::new(
                            format!(
                                "a borrow of _{} is live across suspension point {}",
                                path.local, suspension.point
                            ),
                            "a borrowed value (slice view, text view, reference, borrowed record, or task handle) cannot stay live across a non-tail 'perform' unless it is a view or reference of storage declared outside the handled body that the resumption neither captures nor lets the handler write; end the borrow before the perform or pass an owned value",
                        );
                        rejection.loan = Some(*loan);
                        return Err(rejection.at(name, first_span));
                    }
                }
            }
            for (index, statement) in data.statements.iter().enumerate() {
                let StatementKind::Assign(target, _) = &statement.kind;
                let touched = Self::statement_uses(statement)
                    .iter()
                    .chain([&target.local])
                    .chain(
                        self.info
                            .storage_dead
                            .get(&(block, index))
                            .into_iter()
                            .flatten(),
                    )
                    .any(|local| {
                        loaned.contains(local)
                            || self
                                .aliases
                                .get(local)
                                .is_some_and(|root| loaned.contains(root))
                    })
                    || self.loan_at.contains_key(&(block, index));
                if !touched {
                    self.transfer_statement((block, index), statement, &mut state);
                    note_lent(&state);
                    continue;
                }
                // A whole-local assignment ends the value it replaces: the
                // destination's old loans are not live past this point.
                let mut holders = after[block][index].clone();
                if let StatementKind::Assign(place, _) = &statement.kind
                    && !place.deref
                    && place.field.is_none()
                {
                    holders.remove(&place.local);
                }
                let live = self.live_loans(&state, &holders);
                if let Some(dead) = self.info.storage_dead.get(&(block, index)) {
                    // Storage ends before the statement, where what it reads
                    // is still live.
                    let mut before = after[block][index].clone();
                    before.extend(Self::statement_uses(statement));
                    let live = self.live_loans(&state, &before);
                    for local in dead {
                        self.conflict(&live, *local, &[], Access::Write, "ending the storage of")
                            .map_err(|e| {
                                self.escape(e, &state, &before).at(name, statement.span)
                            })?;
                    }
                }
                let StatementKind::Assign(place, rvalue) = &statement.kind;
                let check = || -> Result<(), Rejection> {
                    if let Some(&id) = self.loan_at.get(&(block, index)) {
                        let loan = &self.loans[id].1;
                        let access = if loan.borrow == Borrow::Exclusive {
                            Access::Write
                        } else {
                            Access::Read
                        };
                        // A pattern's other bindings, the other side of a
                        // split, and elements proved at other indices are
                        // distinct positions.
                        let mut live = live.clone();
                        for group in &self.info.siblings {
                            if group.contains(&(block, index)) {
                                live.retain(|other, _| !group.contains(&self.loans[*other].0));
                            }
                        }
                        live.retain(|other, _| {
                            !self.distinct_elements(id, *other) && !self.is_ancestor(*other, id)
                        });
                        self.conflict(
                            &live,
                            loan.path.local,
                            &loan.path.steps,
                            access,
                            "borrowing",
                        )?;
                    } else if let Rvalue::FnValue { captures, .. } = rvalue {
                        // Address captures are loans, checked below.
                        for capture in captures {
                            if let Capture::Value(operand) = capture {
                                self.operand_access(&live, operand)?;
                            }
                        }
                    } else if !self.aliases.contains_key(&place.local) {
                        // Copying a reference into a copy temporary is not
                        // an access: using the temporary is.
                        for operand in rvalue_operands(rvalue) {
                            self.operand_access(&live, &operand)?;
                        }
                    }
                    // A write through a reference is a write to its referent:
                    // it conflicts with a live reborrow of the reference,
                    // also through a copy temporary of it.
                    let written = if place.deref {
                        self.aliases
                            .get(&place.local)
                            .copied()
                            .unwrap_or(place.local)
                    } else {
                        place.local
                    };
                    self.conflict(
                        &live,
                        written,
                        &self.place_steps(place),
                        Access::Write,
                        "writing",
                    )?;
                    // A statement's implicit loans: a closure's address
                    // captures and reborrowing copies. Closures may share a
                    // scalar cell: cell loans never conflict with each other.
                    for loan in self.captures_at.get(&(block, index)).into_iter().flatten() {
                        let path = &self.loans[*loan].1.path;
                        let access = if self.loans[*loan].1.borrow == Borrow::Exclusive {
                            Access::Write
                        } else {
                            Access::Read
                        };
                        let mut live = live.clone();
                        if self.cells.contains(loan) {
                            live.retain(|other, _| !self.cells.contains(other));
                        }
                        self.conflict(&live, path.local, &path.steps, access, "borrowing")?;
                    }
                    Ok(())
                };
                check().map_err(|e| e.at(name, statement.span))?;
                self.transfer_statement((block, index), statement, &mut state);
                note_lent(&state);
            }
            let mut holders = after[block][data.statements.len()].clone();
            if let TerminatorKind::Call { destination, .. } = &data.terminator.kind {
                holders.remove(destination);
            }
            let live = self.live_loans(&state, &holders);
            if let Some(dead) = self.info.storage_dead.get(&(block, data.statements.len())) {
                // Storage ends before a call or switch, which still reads its
                // operands. A return's value is read before the frame's
                // storage ends, and a returned local loan is its own error.
                let mut before = after[block][data.statements.len()].clone();
                if !matches!(data.terminator.kind, TerminatorKind::Return(_)) {
                    before.extend(Self::terminator_uses(&data.terminator.kind));
                }
                let live = self.live_loans(&state, &before);
                for local in dead {
                    self.conflict(&live, *local, &[], Access::Write, "ending the storage of")
                        .map_err(|e| {
                            self.escape(e, &state, &before)
                                .at(name, data.terminator.span)
                        })?;
                }
            }
            let check = || -> Result<(), Rejection> {
                match &data.terminator.kind {
                    TerminatorKind::Call {
                        callee,
                        args,
                        destination,
                        ..
                    } => {
                        // The arguments are read together: each is checked
                        // against what the others hold too (`both(&r, r)`
                        // moves `r` while the first argument borrows it).
                        let mut before = holders.clone();
                        before.extend(Self::terminator_uses(&data.terminator.kind));
                        let live_before = self.live_loans(&state, &before);
                        let without = |operand: &Operand| {
                            let own = self.carried(&state, operand);
                            live_before
                                .iter()
                                .filter(|(loan, _)| !own.contains(loan))
                                .map(|(loan, exclusive)| (*loan, *exclusive))
                                .collect::<BTreeMap<_, _>>()
                        };
                        for arg in args {
                            // `v = Vec.push(v, x)` moves `v` to replace it.
                            let replaced = matches!(arg, Operand::Move(place)
                                if !place.deref && place.field.is_none()
                                    && (place.local == *destination
                                        || self.moved_back.get(destination) == Some(&place.local)));
                            self.operand_access(&without(arg), arg).map_err(|mut rejection| {
                                if replaced && rejection.message.starts_with("cannot move an owner") {
                                    rejection.message = "cannot replace an owner while a slice view or reference borrows it".into();
                                }
                                rejection
                            })?;
                        }
                        // One exclusive reference passed twice is two
                        // aliasing exclusive borrows (`swap(r, r)`).
                        let mut passed = BTreeSet::new();
                        for arg in args {
                            let (Operand::Copy(place) | Operand::Move(place)) = arg else {
                                continue;
                            };
                            if place.deref || place.field.is_some() {
                                continue;
                            }
                            let root = self
                                .aliases
                                .get(&place.local)
                                .copied()
                                .unwrap_or(place.local);
                            if matches!(self.body.locals[root].ty, Type::Ref(RefKind::Exclusive, _))
                                && !passed.insert(root)
                            {
                                return Err(Rejection::new(
                                    format!("passing _{root} twice"),
                                    "cannot pass one exclusive reference twice to the same call: the two borrows would alias",
                                ));
                            }
                        }
                        if let Callee::Indirect(function) = callee {
                            self.operand_access(&without(function), function)?;
                        }
                        // A two-phase loan activates here: using it is a
                        // write to its place, so no other argument may hold
                        // a loan overlapping it (`take(&mut p, &p)`).
                        let operands = args.iter().chain(match callee {
                            Callee::Indirect(function) => Some(function),
                            _ => None,
                        });
                        for operand in operands {
                            let carried = self.carried(&state, operand);
                            let others = live_before
                                .iter()
                                .filter(|(loan, _)| !carried.contains(loan))
                                .map(|(loan, exclusive)| (*loan, *exclusive))
                                .collect::<BTreeMap<_, _>>();
                            for loan in &carried {
                                if self.is_placeholder(*loan)
                                    || self.loans[*loan].1.borrow != Borrow::Exclusive
                                    || state[self.activated()].contains(loan)
                                {
                                    continue;
                                }
                                let path = &self.loans[*loan].1.path;
                                let mut others = others.clone();
                                others.retain(|other, _| {
                                    !self.distinct_elements(*loan, *other)
                                        && !self.is_ancestor(*other, *loan)
                                        && !self.is_ancestor(*loan, *other)
                                });
                                self.conflict(
                                    &others,
                                    path.local,
                                    &path.steps,
                                    Access::Write,
                                    "borrowing",
                                )?;
                            }
                        }
                    }
                    TerminatorKind::Drop { place, .. } if !place.deref => {
                        // Worded by why it drops: `drop(x)`, the old value
                        // of an assignment, or the end of the owner's scope.
                        let kind = self.info.drop_kinds.get(&block).copied();
                        let what = match kind {
                            Some(super::DropKind::Explicit) => "dropping",
                            Some(super::DropKind::Replace) => "writing",
                            None => "ending the storage of",
                        };
                        let checked = self.conflict(
                            &live,
                            place.local,
                            &self.place_steps(place),
                            Access::Write,
                            what,
                        );
                        if kind.is_none() {
                            checked.map_err(|e| self.escape(e, &state, &holders))?;
                        } else {
                            checked?;
                        }
                    }
                    TerminatorKind::Return(value) => {
                        if let Some(loan) = self
                            .carried(&state, value)
                            .into_iter()
                            .find(|loan| self.is_local_loan(*loan))
                        {
                            let mut rejection = Rejection::new(
                                format!(
                                    "the result borrows local _{}, which does not outlive the call",
                                    self.loans[loan].1.path.local
                                ),
                                if self.body.result.is_view() {
                                    "borrowed return would dangle: the returned view borrows a stack local or temporary, which does not outlive the call"
                                } else if matches!(self.body.result, Type::Ref(..)) {
                                    "returned reference would dangle: it borrows a stack local, a record value, or another non-reference place, which does not outlive the call"
                                } else {
                                    "returned borrowed record would dangle: it borrows a stack local or temporary, which does not outlive the call"
                                },
                            );
                            rejection.loan = Some(loan);
                            return Err(rejection);
                        }
                    }
                    _ => {}
                }
                Ok(())
            };
            check().map_err(|e| e.at(name, data.terminator.span))?;
        }
        Ok(())
    }
}

/// The contract's rejecting traces (docs/borrow-model-contract.md), on
/// hand-built check MIR: the tree checker rejects their source programs
/// before any MIR exists, so this is how the loan-set checker meets them.
#[cfg(test)]
mod tests {
    use super::*;

    /// A real program's array, shared view and exclusive view types.
    fn types() -> (Executable, Type, Type, Type) {
        let program = crate::executable::check(
            "fn types(a: [i64; 4], s: &[i64], m: &mut [i64]) -> i64 ! {} { 0 }
             fn main() -> i64 ! {} { 0 }",
        )
        .unwrap();
        let f = program
            .functions
            .iter()
            .find(|f| f.name == "types")
            .unwrap();
        let (array, shared, exclusive) = (f.locals[0].ty, f.locals[1].ty, f.locals[2].ty);
        (program, array, shared, exclusive)
    }

    struct Test {
        locals: Vec<Type>,
        blocks: Vec<(Vec<(LocalId, Rvalue)>, TerminatorKind)>,
        info: CheckInfo,
    }

    fn local(ty: Type) -> LocalDecl {
        LocalDecl {
            ty,
            mutable: true,
            temporary: false,
        }
    }

    fn view(source: ViewSource, start: Option<Operand>, end: Option<Operand>) -> Rvalue {
        Rvalue::View {
            source,
            start,
            end,
            element: Type::I64,
            check: false,
            text: false,
        }
    }

    fn copy(local: LocalId) -> Rvalue {
        Rvalue::Use(Operand::Copy(Place::local(local)))
    }

    fn write(array: Type) -> Rvalue {
        Rvalue::Aggregate(array, 0, Vec::new())
    }

    fn path(local: LocalId, steps: Vec<PathStep>) -> BorrowPath {
        BorrowPath { local, steps }
    }

    fn whole() -> PathStep {
        PathStep::Subrange {
            start: None,
            end: None,
        }
    }

    impl Test {
        fn loan(mut self, block: BlockId, index: usize, borrow: Borrow, path: BorrowPath) -> Self {
            self.info
                .loans
                .insert((block, index), Loan { borrow, path });
            self
        }
        fn run(self, program: &Executable) -> Result<(), String> {
            let body = Body {
                name: "t".into(),
                parameters: 0,
                locals: self.locals.into_iter().map(local).collect(),
                blocks: self
                    .blocks
                    .into_iter()
                    .map(|(statements, terminator)| BasicBlock {
                        statements: statements
                            .into_iter()
                            .map(|(destination, rvalue)| Statement {
                                kind: StatementKind::Assign(Place::local(destination), rvalue),
                                span: crate::Span::default(),
                            })
                            .collect(),
                        terminator: Terminator {
                            kind: terminator,
                            span: crate::Span::default(),
                        },
                        unwind: None,
                    })
                    .collect(),
                result: Type::I64,
                builtins: Builtins(Vec::new()),
                coercions: Coercions(Vec::new()),
            };
            Checker::new(program, &body, &self.info)
                .run()
                .map_err(|rejection| rejection.reason)
        }
    }

    fn done() -> TerminatorKind {
        TerminatorKind::Return(Operand::Constant(0, Type::I64))
    }

    #[test]
    fn a_second_shared_borrow_keeps_the_owner_borrowed() {
        // owner -> two shared borrows -> mutate owner -> use the second.
        let (program, array, shared, _) = types();
        let test = |write_before_use: bool| {
            let mut statements = vec![
                (1, view(ViewSource::Array(0), None, None)),
                (2, view(ViewSource::Array(0), None, None)),
                (3, copy(1)),
            ];
            if write_before_use {
                statements.push((0, write(array)));
                statements.push((3, copy(2)));
            } else {
                statements.push((3, copy(2)));
                statements.push((0, write(array)));
            }
            Test {
                locals: vec![array, shared, shared, Type::I64],
                blocks: vec![(statements, done())],
                info: CheckInfo::default(),
            }
            .loan(0, 0, Borrow::Shared, path(0, vec![whole()]))
            .loan(0, 1, Borrow::Shared, path(0, vec![whole()]))
            .run(&program)
        };
        assert!(test(true).unwrap_err().contains("writing _0"));
        // After the last use of both, the owner may change.
        test(false).unwrap();
    }

    #[test]
    fn a_loan_made_after_a_loan_free_block_reaches_later_blocks() {
        // bb0 holds no loan; bb1 borrows; bb2 writes the owner and then
        // uses the borrow. bb1 must be visited even though it receives
        // nothing, or bb2 never sees the loan.
        let (program, array, shared, _) = types();
        let result = Test {
            locals: vec![array, shared, Type::I64],
            blocks: vec![
                (
                    vec![(2, Rvalue::Use(Operand::Constant(0, Type::I64)))],
                    TerminatorKind::Goto(1),
                ),
                (
                    vec![(1, view(ViewSource::Array(0), None, None))],
                    TerminatorKind::Goto(2),
                ),
                (vec![(0, write(array)), (2, copy(1))], done()),
            ],
            info: CheckInfo::default(),
        }
        .loan(1, 0, Borrow::Shared, path(0, vec![whole()]))
        .run(&program);
        assert!(result.unwrap_err().contains("writing _0"));
    }

    #[test]
    fn a_live_exclusive_child_suspends_its_parent() {
        // exclusive parent -> exclusive child -> access parent -> use child.
        let (program, array, _, exclusive) = types();
        let child = Operand::Copy(Place::local(1));
        let test = |parent_first: bool| {
            let mut statements = vec![
                (1, view(ViewSource::Array(0), None, None)),
                (2, view(ViewSource::Value(child), None, None)),
            ];
            if parent_first {
                statements.extend([(3, copy(1)), (3, copy(2))]);
            } else {
                statements.extend([(3, copy(2)), (3, copy(1))]);
            }
            Test {
                locals: vec![array, exclusive, exclusive, Type::I64],
                blocks: vec![(statements, done())],
                info: CheckInfo::default(),
            }
            .loan(0, 0, Borrow::Exclusive, path(0, vec![whole()]))
            .loan(
                0,
                1,
                Borrow::Exclusive,
                path(1, vec![PathStep::Deref, whole()]),
            )
            .run(&program)
        };
        // Passing the exclusive parent on is a use of it.
        assert!(test(true).unwrap_err().contains("using _1"));
        // The child's last use releases the parent.
        test(false).unwrap();
    }

    #[test]
    fn split_halves_are_disjoint_but_keep_the_root() {
        let (program, array, _, exclusive) = types();
        let middle = Operand::Constant(2, Type::I64);
        let parent = Operand::Copy(Place::local(1));
        let test = |replace_root: bool| {
            let mut statements = vec![
                (1, view(ViewSource::Array(0), None, None)),
                (2, view(ViewSource::Value(parent), None, Some(middle))),
                (3, view(ViewSource::Value(parent), Some(middle), None)),
            ];
            if replace_root {
                statements.push((0, write(array)));
            }
            statements.extend([(4, copy(2)), (4, copy(3))]);
            // The builder records one split's sides as siblings.
            let info = CheckInfo {
                siblings: vec![BTreeSet::from([(0, 1), (0, 2)])],
                ..CheckInfo::default()
            };
            Test {
                locals: vec![array, exclusive, exclusive, exclusive, Type::I64],
                blocks: vec![(statements, done())],
                info,
            }
            .loan(0, 0, Borrow::Exclusive, path(0, vec![whole()]))
            .loan(
                0,
                1,
                Borrow::Exclusive,
                path(
                    1,
                    vec![
                        PathStep::Deref,
                        PathStep::Subrange {
                            start: None,
                            end: Some(middle),
                        },
                    ],
                ),
            )
            .loan(
                0,
                2,
                Borrow::Exclusive,
                path(
                    1,
                    vec![
                        PathStep::Deref,
                        PathStep::Subrange {
                            start: Some(middle),
                            end: None,
                        },
                    ],
                ),
            )
            .run(&program)
        };
        test(false).unwrap();
        assert!(test(true).unwrap_err().contains("writing _0"));
    }

    #[test]
    fn a_result_cannot_borrow_local_storage() {
        let (program, array, shared, _) = types();
        let result = Test {
            locals: vec![array, shared],
            blocks: vec![(
                vec![(1, view(ViewSource::Array(0), None, None))],
                TerminatorKind::Return(Operand::Move(Place::local(1))),
            )],
            info: CheckInfo::default(),
        }
        .loan(0, 0, Borrow::Shared, path(0, vec![whole()]))
        .run(&program);
        assert!(result.unwrap_err().contains("the result borrows local _0"));
    }

    #[test]
    fn storage_cannot_end_under_a_live_loan() {
        let (program, array, shared, _) = types();
        let mut info = CheckInfo::default();
        info.storage_dead.insert((0, 1), vec![0]);
        let result = Test {
            locals: vec![array, shared, Type::I64],
            blocks: vec![(
                vec![(1, view(ViewSource::Array(0), None, None)), (2, copy(1))],
                done(),
            )],
            info,
        }
        .loan(0, 0, Borrow::Shared, path(0, vec![whole()]))
        .run(&program);
        assert!(result.unwrap_err().contains("ending the storage of _0"));
    }

    #[test]
    fn an_exclusive_loan_held_only_shared_acts_shared() {
        // BORROW-EXCL-VIEW-READ: a shared result of an exclusive borrow lets
        // the owner be read, not written.
        let (program, array, shared, _) = types();
        let test = |write_owner: bool| {
            let access = if write_owner {
                (0, write(array))
            } else {
                (3, copy(0))
            };
            Test {
                locals: vec![array, shared, Type::I64, array],
                blocks: vec![(
                    vec![
                        (1, view(ViewSource::Array(0), None, None)),
                        access,
                        (2, copy(1)),
                    ],
                    done(),
                )],
                info: CheckInfo::default(),
            }
            .loan(0, 0, Borrow::Exclusive, path(0, vec![whole()]))
            .run(&program)
        };
        test(false).unwrap();
        assert!(test(true).unwrap_err().contains("writing _0"));
    }

    #[test]
    fn a_body_local_loan_cannot_cross_a_suspension_point() {
        let (program, array, shared, _) = types();
        let test = |body_local: bool| {
            let mut info = CheckInfo::default();
            info.suspends.insert(1, Suspension { point: 0, body: 0 });
            info.suspendables
                .push(if body_local { vec![0] } else { Vec::new() });
            Test {
                locals: vec![array, shared, Type::I64],
                blocks: vec![
                    (
                        vec![(1, view(ViewSource::Array(0), None, None))],
                        TerminatorKind::Goto(1),
                    ),
                    (vec![(2, copy(1))], done()),
                ],
                info,
            }
            .loan(0, 0, Borrow::Shared, path(0, vec![whole()]))
            .run(&program)
        };
        assert!(
            test(true)
                .unwrap_err()
                .contains("live across suspension point 0")
        );
        // A loan of storage outside the suspendable body may stay live.
        test(false).unwrap();
    }
}
