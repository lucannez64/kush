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
//! In this step it runs in shadow mode (`KUSH_BORROWCK=shadow`): after the
//! tree checker has accepted a program, a rejection here is a disagreement.
use super::drop_flags::rvalue_operands;
use super::*;
use crate::executable::{Pointee, RefKind};
use std::collections::{BTreeMap, BTreeSet};

/// A loan: one of the body's loan statements, or a parameter's placeholder.
type LoanId = usize;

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

/// Check one function's check MIR.
pub(crate) fn check(program: &Executable, index: usize) -> Result<(), String> {
    let (body, info) = super::build::build_check(program, index)?;
    Checker::new(program, &body, &info).run()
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
            // `[..m]` and `[m..]`: the halves of a split.
            (
                PathStep::Subrange {
                    start: a_start,
                    end: a_end,
                },
                PathStep::Subrange {
                    start: b_start,
                    end: b_end,
                },
            ) if (a_end.is_some() && a_end == b_start) || (b_end.is_some() && b_end == a_start) => {
                return false;
            }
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
        let loans = info
            .loans
            .iter()
            .map(|(position, loan)| (*position, loan.clone()))
            .collect::<Vec<_>>();
        let loan_at = loans
            .iter()
            .enumerate()
            .map(|(id, (position, _))| (*position, id))
            .collect();
        let borrowing = body
            .locals
            .iter()
            .map(|local| holds_borrow(program, local.ty, &mut Vec::new()))
            .collect();
        Checker {
            program,
            body,
            info,
            created_by: loan_at_destination(body, &loan_at),
            placeholders: loans.len(),
            loans,
            loan_at,
            borrowing,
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
    fn carried(&self, state: &[BTreeSet<LoanId>], operand: &Operand) -> BTreeSet<LoanId> {
        match operand {
            // A part read out of a value (`(*r).x`) carries loans only when
            // the part itself can hold a borrow.
            Operand::Copy(place) | Operand::Move(place) => match place.field {
                Some(field) if !holds_borrow(self.program, field.ty, &mut Vec::new()) => {
                    BTreeSet::new()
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
        state: &[BTreeSet<LoanId>],
        callee: &Callee,
        args: &[Operand],
    ) -> BTreeSet<LoanId> {
        let mut out = BTreeSet::new();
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
                    Callee::Builtin { .. } => false,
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
        state: &mut [BTreeSet<LoanId>],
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
        // is two-phase; one bound to a source local is active at once.
        if let Some(&loan) = self.loan_at.get(&position)
            && !self.body.locals[place.local].temporary
        {
            let activated = self.activated();
            state[activated].insert(loan);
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
            for owner in boxes {
                state[owner] = payload.clone();
            }
        }
        if !self.borrowing[place.local] {
            return;
        }
        let incoming = if let Some(&loan) = self.loan_at.get(&position) {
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
        if place.deref || place.field.is_some() {
            state[place.local].extend(incoming);
        } else {
            state[place.local] = incoming;
        }
    }

    fn transfer_terminator(&self, block: BlockId, state: &mut [BTreeSet<LoanId>]) {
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
            if self.borrowing[*destination] {
                state[*destination] = self.call_result(state, callee, args);
            }
            state[self.activated()].extend(used);
        }
    }

    /// The state's extra slot after the locals: the activated loans.
    fn activated(&self) -> usize {
        self.body.locals.len()
    }

    /// The origins at each block's entry.
    fn origins(&self) -> Vec<Vec<BTreeSet<LoanId>>> {
        let locals = self.body.locals.len() + 1;
        let mut entry = vec![vec![BTreeSet::new(); locals]; self.body.blocks.len()];
        if self.body.blocks.is_empty() {
            return entry;
        }
        for parameter in 0..self.body.parameters {
            if self.borrowing[parameter] {
                entry[0][parameter].insert(self.placeholders + parameter);
            }
        }
        let mut work = vec![0];
        let mut queued = vec![false; self.body.blocks.len()];
        queued[0] = true;
        while let Some(block) = work.pop() {
            queued[block] = false;
            let mut state = entry[block].clone();
            for (index, statement) in self.body.blocks[block].statements.iter().enumerate() {
                self.transfer_statement((block, index), statement, &mut state);
            }
            self.transfer_terminator(block, &mut state);
            for next in self.successors(block) {
                let mut changed = false;
                for (local, loans) in state.iter().enumerate() {
                    for loan in loans {
                        changed |= entry[next][local].insert(*loan);
                    }
                }
                if changed && !queued[next] {
                    queued[next] = true;
                    work.push(next);
                }
            }
        }
        entry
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
                live.extend(Self::terminator_uses(&data.terminator.kind));
                self.kill_dead(block, data.statements.len(), &mut live);
                for (index, statement) in data.statements.iter().enumerate().rev() {
                    points[index] = live.clone();
                    let StatementKind::Assign(place, _) = &statement.kind;
                    if !place.deref && place.field.is_none() {
                        live.remove(&place.local);
                    }
                    live.extend(Self::statement_uses(statement));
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
    fn live_loans(
        &self,
        state: &[BTreeSet<LoanId>],
        live: &BTreeSet<LocalId>,
    ) -> BTreeMap<LoanId, bool> {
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
        out
    }

    fn conflict(
        &self,
        live: &BTreeMap<LoanId, bool>,
        local: LocalId,
        steps: &[PathStep],
        access: Access,
        what: &str,
    ) -> Result<(), String> {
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
                return Err(format!(
                    "{what} _{local} while a {} loan of it (created at bb{}[{}]) is live",
                    if *exclusive { "exclusive" } else { "shared" },
                    position.0,
                    position.1
                ));
            }
        }
        Ok(())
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
    ) -> Result<(), String> {
        let (place, access, what) = match operand {
            Operand::Copy(place) => (place, Access::Read, "reading"),
            Operand::Move(place) => (place, Access::Write, "moving"),
            Operand::Constant(..) => return Ok(()),
        };
        // Using a reference is an access through it.
        let mut steps = self.place_steps(place);
        if steps.is_empty() && matches!(self.body.locals[place.local].ty, Type::Ref(..)) {
            steps.push(PathStep::Deref);
        }
        self.conflict(live, place.local, &steps, access, what)
    }

    fn run(&self) -> Result<(), String> {
        let entry = self.origins();
        let after = self.liveness();
        let name = &self.body.name;
        for (block, data) in self.body.blocks.iter().enumerate() {
            let mut state = entry[block].clone();
            if let Some(suspension) = self.info.suspends.get(&block) {
                let mut live = after[block].first().cloned().unwrap_or_default();
                if let Some(statement) = data.statements.first() {
                    live.extend(Self::statement_uses(statement));
                }
                let locals = &self.info.suspendables[suspension.body];
                for loan in self.live_loans(&state, &live).keys() {
                    let path = &self.loans[*loan].1.path;
                    if locals.contains(&path.local) && !path.steps.contains(&PathStep::Deref) {
                        return Err(format!(
                            "fn {name}: a borrow of _{} is live across suspension point {}",
                            path.local, suspension.point
                        ));
                    }
                }
            }
            for (index, statement) in data.statements.iter().enumerate() {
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
                            .map_err(|e| format!("fn {name}: {e}"))?;
                    }
                }
                let StatementKind::Assign(place, rvalue) = &statement.kind;
                let check = || -> Result<(), String> {
                    if let Some(&id) = self.loan_at.get(&(block, index)) {
                        let loan = &self.loans[id].1;
                        let access = if loan.borrow == Borrow::Exclusive {
                            Access::Write
                        } else {
                            Access::Read
                        };
                        // A pattern's other bindings are to distinct positions.
                        let mut live = live.clone();
                        for group in &self.info.siblings {
                            if group.contains(&(block, index)) {
                                live.retain(|other, _| !group.contains(&self.loans[*other].0));
                            }
                        }
                        self.conflict(
                            &live,
                            loan.path.local,
                            &loan.path.steps,
                            access,
                            "borrowing",
                        )?;
                    } else {
                        for operand in rvalue_operands(rvalue) {
                            self.operand_access(&live, &operand)?;
                        }
                    }
                    if !place.deref {
                        self.conflict(
                            &live,
                            place.local,
                            &self.place_steps(place),
                            Access::Write,
                            "writing",
                        )?;
                    }
                    Ok(())
                };
                check().map_err(|e| format!("fn {name}: {e}"))?;
                self.transfer_statement((block, index), statement, &mut state);
            }
            let mut holders = after[block][data.statements.len()].clone();
            if let TerminatorKind::Call { destination, .. } = &data.terminator.kind {
                holders.remove(destination);
            }
            let live = self.live_loans(&state, &holders);
            if let Some(dead) = self.info.storage_dead.get(&(block, data.statements.len())) {
                for local in dead {
                    self.conflict(&live, *local, &[], Access::Write, "ending the storage of")
                        .map_err(|e| format!("fn {name}: {e}"))?;
                }
            }
            match &data.terminator.kind {
                TerminatorKind::Call { callee, args, .. } => {
                    for arg in args {
                        self.operand_access(&live, arg)
                            .map_err(|e| format!("fn {name}: {e}"))?;
                    }
                    if let Callee::Indirect(function) = callee {
                        self.operand_access(&live, function)
                            .map_err(|e| format!("fn {name}: {e}"))?;
                    }
                }
                TerminatorKind::Drop { place, .. } if !place.deref => {
                    self.conflict(
                        &live,
                        place.local,
                        &self.place_steps(place),
                        Access::Write,
                        "dropping",
                    )
                    .map_err(|e| format!("fn {name}: {e}"))?;
                }
                TerminatorKind::Return(value) => {
                    if let Some(loan) = self.carried(&state, value).into_iter().find(|loan| {
                        !self.is_placeholder(*loan)
                            && !self.loans[*loan].1.path.steps.contains(&PathStep::Deref)
                    }) {
                        return Err(format!(
                            "fn {name}: the result borrows local _{}, which does not outlive the call",
                            self.loans[loan].1.path.local
                        ));
                    }
                }
                _ => {}
            }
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
            Checker::new(program, &body, &self.info).run()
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
        assert!(test(true).unwrap_err().contains("reading _1"));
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
            Test {
                locals: vec![array, exclusive, exclusive, exclusive, Type::I64],
                blocks: vec![(statements, done())],
                info: CheckInfo::default(),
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
