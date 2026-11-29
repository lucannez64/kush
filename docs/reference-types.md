# One reference type with lifetimes in types

Status: **accepted** (FND-REF-DESIGN). On 2026-11-29 the user took every
recommendation in section 9: R1 region slots, R2 loan sets, R3 all three
relaxations, and R4 the E1 split. It designs
[foundations-review.md](foundations-review.md) section 1. The implementation
nodes are FND-REF-TYPE, FND-BORROWCK, FND-REF-POSITIONS and FND-REF-CLEANUP,
with the steps of section 8. The acceptance test is
[borrow-model-contract.md](borrow-model-contract.md): section 7 maps each of
its traces to the new checker.

## 1. Today

There are six reference forms in `Type` (`executable/ir.rs`):

| Variant | Surface | Words |
| --- | --- | --- |
| `Ref(p)`, `RefMut(p)` | `&T`, `&mut T` (records, `Box`, `Vec`, `Bytes`, `String`) | 1 |
| `Slice(e)`, `SliceMut(e)` | `&[E]`, `&mut [E]` | 4 |
| `Str`, `StrMut` | `&str`, `&mut str` | 4 |

There is also `Annotated(p, label)`, a wrapper that carries an element
lifetime inside `Box<&T>` and `Vec<&T>`.

A lifetime is a string, and strings are stored in five places:

- `reference_labels`, for container elements;
- `BorrowSig`, for a signature's parameters, results, record leaves, closure
  capture results and bounds;
- `parameter_lifetimes`, on each function;
- `Enum.lifetimes` and `Enum.field_lifetimes`, on each record instance;
- `Subst.lifetimes`, while instantiating.

A record's lifetime names are part of its instance key, so `Window<'a>` and
`Window<'b>` are different enum ids. A generic instance has nowhere to put the
lifetime of a reference argument. That is why `pick::<&str>(..)` is rejected,
and why every position that may hold a reference (tuple, enum payload, `Box`,
generic argument, closure, task) was enabled with its own code, if at all.

`ownership.rs` checks loans on the checked tree. A view records its roots and
its ancestry (parent, ancestors), and last use comes from a backward liveness
over slice-view locals only. `recursive_lifetimes.rs`, `local_lifetimes.rs`
and the label environments of `variance.rs` support it: about 5,000 lines on
top of the loan code in `ownership.rs`.

## 2. The type

One constructor replaces the six:

```text
Type::Ref(Borrow, p)      Borrow = Shared | Exclusive
pointees[p] = a sized type T  |  Elements(e) (the unsized [E])  |  Text (the unsized str)
```

- `Elements(e)` and `Text` are types only as a reference pointee. They are
  never the type of a local, field or argument.
- The representation follows the pointee: `&[E]` and `&str` are the existing
  four-word descriptor, and every other reference is one word. No runtime
  layout changes.
- The surface syntax does not change: `&T`, `&mut T`, `&[E]`, `&mut [E]`,
  `&str`, `&mut str`, each with an optional `'a`.
- The rules specific to one pointee stay as rules about that pointee:
  - `&mut str` writes only through the length-preserving `Str.*` operations;
  - `Slice.*` takes `&[E]`;
  - an exclusive reference is affine, whatever it points to.
- The rest of the checker asks helpers such as `ty.reference()`,
  `ty.view_element()` and `ty.is_text_view()` instead of matching on
  variants. Those helpers are the migration path.

The type carries no lifetime. Lifetimes live in region slots (section 3).

### As built: REF-TYPE-CTOR

The kind of pointee is in the constructor, not in the pointee table:

```text
Type::Ref(RefKind, Pointee)      RefKind = Shared | Exclusive
Pointee = Value(p) | Elements(e) | Text
```

- `Value(p)` points to `pointees[p]`, and `Elements(e)` to elements of type
  `pointees[e]`.
- `Type` stays `Copy` and flat, and the old forms map one to one: `Ref(p)`
  is `Ref(Shared, Value(p))`, `SliceMut(e)` is `Ref(Exclusive, Elements(e))`,
  `StrMut` is `Ref(Exclusive, Text)`, and so on.
- So the change was a mechanical rewrite of all 566 uses. A pattern over
  both kinds is `Ref(_, Value(p))`.
- The existing helpers (`is_ref`, `is_view`, `is_text`, `is_mut_slice`) are
  unchanged.
- Behavior is unchanged: the whole suite passes as before.

## 3. Lifetimes as region slots

Every type has an ordered list of **region slots**. The list is a pure
function of the type's shape:

```text
slots(&'r T)        = [r] ++ slots(T)
slots(N<'l.., T..>) = [l..] ++ slots(T1) ++ ... ++ slots(Tn)     -- records, enums, Vec, Box, Option, Task
slots((A, B, ..))   = slots(A) ++ slots(B) ++ ..
slots([E; n])       = slots(E)              slots(Elements(e)) = slots(e)
slots(union)        = slots of the alternatives, in normalized order
slots(closure)      = [c]                   -- one capture slot, `+ 'c` (section 6.6)
slots(fn<'a..>(..)) = []                    -- an arrow binds its own lifetimes
scalars, owners without type arguments, Text = []
```

A local, a field and an argument each carry their erased `Type` plus one
region per slot. A signature is a list of such region-annotated types:

```text
RType = (Type, [Region])
Region = Param(i) | Static | Var(i)    -- a declared lifetime, 'static, or a checker variable
FnSig  = { lifetimes, bounds: [(long, short)], params: [RType], result: RType }
```

`FnSig` replaces `BorrowSig`, `parameter_lifetimes`, the record-leaf lists
and `CaptureResultSig`. The position of a borrow inside a value is its slot
index, so a reference in a tuple, an enum payload, a `Vec` or a generic
argument needs no code of its own. The per-position rejections, about 460
diagnostics, become deletable.

**Instance keys are erased.** A record's lifetime parameters are declared on
its definition, not stored in its instance, so `Window<'a>` and `Window<'b>`
are one enum id. A generic is instantiated with erased types, and bodies are
still checked once per erased instance (today's model). In the body of
`pick<T>` instantiated at `&str`, the slot of `T` is a lifetime parameter of
that instance. The body may not relate it to anything else, which is the
generic contract. At the call, substituting `T := &'r str` into the signature
gives `pick<'t>(x: &'t str) -> &'t str`, and the call site uses that.

**Variance is per slot.** In `&'r T`, `r` is covariant, and the slots of `T`
are covariant under `&` and invariant under `&mut`. A nominal type takes its
variance from the finite table that `variance.rs` already computes, extended
from lifetime parameters to type arguments. Arrow parameters are
contravariant. This replaces the occurrence-specific label environments.

**Elision is today's rule:** one input borrow names the result. Section 9, R4,
covers inferred bounds.

### As built: REF-TYPE-SLOTS

- **`runtime_types::region_slots(ty, outer)`** lists a type's slots in the
  order above, named from today's tables:
  - a reference's own lifetime from `outer`;
  - a record's lifetime arguments from `Enum.lifetimes`;
  - a structural record's fields from `field_lifetimes`;
  - a container element's from its `Annotated` label.

  `Task<T>` has its payload's slots. A closure's capture slot comes with
  FND-CLOSURE-BORROW.
- **`FnRegions::of`** gives a signature's slots and bounds: universal
  regions for the borrow checker.
- **`KUSH_CHECK_SLOTS=1`** checks, at every signature:
  - each parameter and result type has slots exactly when `has_borrow`
    says it holds a borrow;
  - a borrowed record's slots name every lifetime its field leaves
    (`borrow_leaves`) carry;
  - every bound relates lifetimes the slots or the declaration name.

  The whole suite passes with it on.
- **R4** is in force for bounds between named lifetimes: a method, a
  `pub` function and an exported function must write the outlives bounds
  their bodies need (`Functions::bound_inferable` holds the private free
  functions). One test changed: an inherent method that relied on an
  inferred bound now declares it. No std or example signature needed one.
- **Not yet enforced:** a bound on an elided result lifetime is still
  inferred everywhere. Its explicit form, a result drawn from several
  inputs through recursion, can't be checked before the loan-set checker,
  so it moves to FND-BORROWCK-LOANS.

## 4. The check MIR

The borrow checker runs on the MIR, not the tree. The MIR that the backends
consume is built after `suspend::lower` has rewritten handled bodies into
state machines, so the checker needs its own build. It comes from the checked
tree before lowering, and differs from the backend MIR as follows:

| Addition | Why |
| --- | --- |
| `Rvalue::Ref(Borrow, BorrowPath)`, with `Borrow = Shared, Exclusive, TwoPhase` | each one creates a loan; today `Ref(Place)` has neither kind nor path |
| `BorrowPath = local, then Field(word range), Deref, Index(operand, distinct-from), ConstIndex(k), Subrange` | overlap tests; `distinct-from` lists the earlier element borrows the checker's facts proved different |
| `StatementKind::StorageDead(local)` at scope ends | "would outlive the lexical scope of its owner" |
| `Terminator::Suspend { next }` for a `Suspend` point in a `Suspendable` body | the suspension borrow rule (6.7) |
| region slots on every local | origins |
| a region signature on every builtin callee (`Slice.get`, views, `split_at_mut`, `Vec.push`, ...) | so only `Ref` creates loans, and builtins only move them |

A view `&v[i..j]` becomes a `Ref` of `v` followed by the view builtin,
`view<'a>(&'a Vec<E>, ..) -> &'a [E]`. Staged and generated functions are
checked as well, wherever `ownership::check_generated` runs today.

### As built: BORROWCK-MIR

`mir::build::build_check` builds the check MIR. Its input is the tree
before `suspend::lower`, which `executable::check_program_unlowered` returns.
The design's table differs in these ways:

- **Side tables, not new IR forms.** `mir::CheckInfo` records the
  following by position, so the shared `Body`, `Rvalue`, `StatementKind` and
  `TerminatorKind` are unchanged and the backends never see any of it. No
  pass runs on a check body (not even drop-flag elimination or copy
  propagation), so positions stay valid.
  - **Loans:** each `Ref`, view and element address, with its kind and
    path, by its statement. The kind comes from the destination's
    reference type. The path is the local, `Deref`, `Field` word range,
    `Index`, `ConstIndex` or `Subrange`.
  - **Storage ends:** at each tree block's end, and on every `break`,
    `continue` and `return` that leaves the scope. A `match` arm's bindings
    end after its body, and at the next arm's start, which is where a failed
    guard goes.
  - **Suspension points:** the block after each `Suspend`'s handler call,
    with the locals bound inside its suspendable body. A `Suspendable` body
    runs inline.
- **Moved to BORROWCK-LOANS**, which needs REF-TYPE-SLOTS anyway:
  - two-phase borrows (every exclusive borrow is plain `Exclusive` here);
  - `Index`'s `distinct-from` list;
  - region slots on locals, and builtin region signatures.
- **Staged programs** are covered: their check MIR is built after their
  staged declarations are materialized, and for the functions that
  `Code.compile` generates at run time.

`kush mir FILE --check` prints a check body, then its loans, storage ends
and suspension points as comments. With `KUSH_CHECK_MIR=1`, every checked
program builds the check MIR of every function, including generated ones,
and fails to compile if one does not build. The whole suite passes with it
on.

## 5. Origins are sets of loans

The model is Polonius's, not NLL's. An origin is the set of loans that a
region slot may hold. Section 9, R2, compares the two.

**Loans.** Each `Ref(kind, path)` at point P creates a loan `L = (path, kind,
P)`. Each declared lifetime `'a` of the function has a placeholder loan `ℓa`,
which stands for the caller's storage.

**Flow.** A forward dataflow computes, at each point, the contents of every
origin:

- At entry, a parameter slot of lifetime `'a` holds `{ℓa}`.
- `x = Ref(k, path)` sets `x`'s outer slot to `{L}` plus the loans of the
  origins that `path` dereferences. This is a reborrow: the child holds its
  parent's loans.
- `x = rvalue` or a call: for each slot of `x`, the related argument slots
  flow into it. The relation comes from the callee's signature (instantiated
  with fresh variables at the call), or from variance for a plain move or
  copy. Covariant slots flow forward. Invariant slots are merged into one
  equivalence class for the whole function, which is conservative and cheap.
- Assigning a whole local replaces the contents of its slots (strong update).
  Assigning a field, or writing through a deref, adds to them (weak update).

**Liveness.** A backward liveness over locals covers every local, not only
slice views. Dropping a value whose type has no unwind cleanup does not use
its slots, since a reference owns nothing.

**Live loans and their mode.** A loan `L` is live at P when some local live
at P has a slot holding `L`. Its mode at P is exclusive if some such slot is
the slot of a `&mut` (or is nested under one), and shared otherwise. An
exclusive loan held only by shared slots therefore acts as a shared loan. That
is the user's BORROW-EXCL-VIEW-READ decision, derived rather than special-cased.

**Conflicts.** At each access of a place `p` at P, take the live loans whose
path overlaps `p`:

| Access | Conflicts with |
| --- | --- |
| read, copy, shared `Ref` | live exclusive loans |
| write, move, `Drop`, replace, exclusive `Ref` | any live loan |
| `StorageDead(x)` | any live loan rooted at `x` |

Two-phase loans are shared until their activation, the call that uses them.

**Overlap.** Two paths overlap when they share a root and neither has diverged
from the other:

- fields diverge when their word ranges are disjoint;
- `ConstIndex(j)` and `ConstIndex(k)` diverge when `j ≠ k`;
- `Index` diverges only from the paths in its `distinct-from` list;
- `Subrange` diverges from nothing, so there is still no range algebra.

An access through `*r` touches paths rooted at `*r`, so the loans it can
conflict with are reborrows of `r`.

**Universal checks.** These are what the caller's storage requires:

- At `Return`, a slot of lifetime `'b` in the result may hold only
  placeholders `ℓa` with a declared or inferred `'a: 'b`. A local loan in the
  result is "does not live long enough".
- A write into a parameter's invariant slot of lifetime `'b`, for example the
  pointee of `&mut Holder<'b>`, obeys the same rule.
- Each bound `'a: 'b` that the callee's signature needs must follow from the
  caller's bounds, or from the loans the caller passed.

### As built: BORROWCK-LOANS

`mir::borrowck` runs on the check MIR. With `KUSH_BORROWCK=shadow`, it
checks every program the rest of the pipeline accepted, generated code
included; any rejection is a disagreement and fails the compile.
`mir::loan_check` runs it on one program, for tests. Compared with the
model above:

- **Origins are per local**, the union of its slots' loans. Per-slot
  origins come with the switch.
- **References.** A reference reaches its referent's loans. A value read
  through a reference carries what the referent holds, not the
  reference's own borrow.
- **Calls.**
  - A builtin's borrowed result carries the loans its arguments' containers
    hold, never an argument's own borrow of the container.
  - A function's result carries an argument's loans when the lifetimes of
    the two meet in its signature. The argument's own borrow flows only
    through a named parameter lifetime that reaches the named result.
- **Writes through a reference** are not followed, except
  `Box.set(&mut b, v)`, which replaces the box's loans with the payload's.
- **Two-phase borrows:** an exclusive loan held by a builder temporary
  (an argument's autoref) acts shared until a call uses it. One bound to a
  source local is active at once.
- **Conflicts and lifetimes:**
  - A loan through a reference conflicts with uses of the reference, not
    with ending or overwriting it.
  - Split halves `[..m]` and `[m..]` with the same `m` are disjoint.
  - The references one pattern binds (`[x, ..rest]`, `[p, .., q]`) are
    siblings, which never conflict with each other: the check MIR records
    them as a group (`CheckInfo::siblings`). A pattern's rest view and its
    elements counted from the end are loans too.
  - A whole-local assignment ends the value it replaces.
  - Storage ends against what is live just before it.

The suite, every example and every example project pass in shadow mode
with no disagreement.

The contract's rejecting traces are unit tests on hand-built check MIR
(`mir::borrowck::tests`): two shared borrows then an owner write, a live
exclusive child under its parent, split halves and their root, a local
loan in the result, storage ending under a loan, BORROW-EXCL-VIEW-READ,
and a loan across a suspension point. The tree checker rejects those
programs before any MIR exists. The accepting traces run on both checkers
(`tests/borrowck_loans.rs`).

**Left for BORROWCK-SWITCH:**
- per-slot origins and writes through references;
- `Index` disjointness from facts;
- the R3 relaxations;
- R4 for elided results;
- making the new checker decide.

### As built: BORROWCK-SWITCH

The loan-set checker decides. `mir::loan_decide` runs it on every program
the tree checker accepted (and on staged code in `runtime_compile`), before
suspension lowering, whose own error wins when both reject. Its rejection is
a diagnostic at the conflicting access, with a note where the loan was taken.
`KUSH_BORROWCK=off` skips it, and the shadow mode is gone.

The tree checker's loan rules are the oracle for one step: they still run and
still reject, except for the R3 relaxations, which only the new checker
decides. A program is accepted when both accept. The two cannot simply be
swapped: `ownership.rs` stops at its first error and its loan state drives
its move and drop tracking, and the new checker has no universal checks yet
for a borrow stored through a parameter, so it is not yet a superset of the
old rules. FND-REF-CLEANUP deletes the old loan half once it is.

- **R3a.** Dropping a shared view or reference local while a child derived
  from it is live is accepted. The child keeps the owner's loan.
- **R3b.** `let mut` view and reference locals can be rebound. The tree
  checker rebinds a reference's origins as it does a view's. It no longer
  rejects an outer view or reference rebound to block-local storage at the
  block's end. The new checker rejects it there only if the binding is used
  afterwards.
- **R3c** was already true: the tree checker's last-use release covers
  reference locals as well as views (`borrowck_loans::r3c_*`).
- **Writes through references** are followed: a write through `*r`, or a
  call taking `&mut` whose referent can hold a borrow, adds what it stores to
  each local `r` may point into, and to `r`.
- Storage that ends just before a call or switch is checked against what
  that terminator reads. A return reads its value before the frame's storage
  ends.
- **Per-field origins.** A record local built field by field, copied, or
  structurally coerced keeps one loan set per field beside its whole set. A
  field read carries only its field's loans, and a coercion keeps only the
  kept fields' loans, so a dropped field's loan is released
  (`borrowing_references::structural_record_coercion_keeps_per_field_borrows`).
  Any other change to the local drops its per-field sets. At a join they
  merge field by field, or drop when one predecessor lacks them.
- **Fixes found on the way:**
  - The origin dataflow queued a block only when it gained a loan, so a
    block reached with none was never visited, and the loans it created
    never reached later blocks. Every reachable block is now visited, in
    reverse postorder (`a_loan_made_after_a_loan_free_block_reaches_later_blocks`).
  - The suite found a view rebound to a block-local array and read by the
    next call. That was the terminator storage-end case above.
- **Cost.** A body without loans is skipped. The state has sets only for
  locals that can hold a borrow, liveness tracks only those locals, and live
  loans are computed only where a statement touches a borrowed local. The
  first check of a program that is checked again with `std.sched` skips the
  loan check. `kush check` on the example projects (dev build, 2026-11-29):
  kernel 460 → 610 ms, tactics 540 → 640 ms, gameboy 1970 → 2020 ms.
  FND-REF-CLEANUP removes the old loan half, which pays some of that back.

**Left:** per-slot origins inside references and containers, `Index`
disjointness from facts, universal checks for borrows stored through
parameters, and R4 for elided results. These go with FND-REF-CLEANUP, which
needs the new checker to reject everything the old loan rules reject.

### As built: BORROWCK, first part (the oracle)

FND-BORROWCK replaces the ancestry walk of `ownership.rs`. Its local
loan-conflict and escape rules (about 35 sites) now go through
`local_loan_rule`. With `KUSH_OLD_LOANS=soft` they report nothing, so the
loan-set checker decides alone. Two measurements compare the two checkers:
- `scripts/borrowck-oracle.py` extracts the 1395 programs that `rejects(..)`
  calls check and lists those accepted in soft mode.
- The whole suite in soft mode also covers the other ways tests reject.

The first measurement showed 150 soft-mode test failures. 86 were only
wording, and 46 were programs the loan-set checker accepted. Closing them
took these changes to `mir::borrowck` and the check MIR:
- **Paths through temporaries.** A loan path rooted at a temporary assigned
  once, from a copy of a reference or by a loan (an element address, an
  autoref), is rewritten onto what it names. Two element references through
  different copies then meet. A loan never conflicts with a loan it was
  taken through.
- **Copies.** Copying a reference into such a temporary is not an access;
  using the temporary is an access through the reference it copies, also
  when written through. A copy of an exclusive reference kept in a source
  local or a closure is a reborrow loan.
- **Holders.** A loan statement's destination holds its loan whatever its
  type: an element address is a word-typed temporary.
- **Activation.** A loan bound to a source local activates every loan the
  bound value carries. An exclusive loan through an autoref temporary
  (`&mut v[..]` borrows `v` through `&v`) makes the autoref's loan
  exclusive. A two-phase loan activated by a call is a write against what
  the other arguments hold.
- **Calls.** Passing an exclusive reference on is a write. Each argument is
  checked against what the others hold (`both(&r, r)`). One exclusive
  reference passed twice is rejected.
- **Builtins.** A builtin that returns a container may store a borrow
  argument in it (`Vec.push(v, &x)`, `[&a]`). One that returns a reference
  reads it from a receiver. `Vec.clear` and a compiled entry address carry
  nothing, and `dyn`/union dispatch carries every argument.
- **Splits and indices.** The two sides of one `split_at_mut` are a sibling
  group (recorded by the builder) instead of matching bounds, which could
  name a local that changed. Element places proved distinct by
  `Function::index_relations` (`CheckInfo::index_places`) do not conflict.
- **Closures, tasks, writes.**
  - A closure's address captures are loans, exclusive when it writes them.
    Capture loans of one cell never conflict.
  - A spawned task's closure lends its loans until the function returns.
  - `Box.set` into a box that is not a whole local adds the payload's loans
    to what holds it.
- **Ordering.**
  - The origin dataflow visits every reachable block. Before, a block
    reached with no loans was skipped.
  - A block's place-reading value is read before its storage ends.
  - `drop` of plain data is a move.
- **Precision.** Origins are per field for records (above).

After these, the whole suite passes in both modes. In soft mode the
remaining difference is one gap and some relaxations:
- **Gap: handler state.** A handler closure's captured local, written while
  the handled body runs (`stateful_handlers::handler_state_stays_borrowed_while_the_body_runs`).
  The handler frame holds the closure from `HandlerPush` to `HandlerPop`,
  which the check MIR does not pair yet.
- **Relaxations: memory-safe programs only the old rules reject.**
  - A read of a receiver or view while its own call or subview is being
    built (`pair.0.bump(pair.0.look())`, `&mut s[Slice.get(s, 0)]`). Rust's
    two-phase borrows accept these.
  - A write or exclusive use of a parent view inside a subview's bounds,
    before the child exists (`&mut view[0..consume(view)]`).
  - An exclusive borrow that ends inside an argument before the next one
    borrows the owner (`both(if c { f(&mut k, 1) } else { 0 }, &k)`).
  - `DynArray.pop(a)` of an inline array while a view of `a` is live: `pop`
    takes a copy, and the view keeps seeing the unchanged original.

### As built: BORROWCK, second part (the switch)

The user accepted every relaxation above (2026-11-29). The old local rules
are now off: `local_loan_rule` reports nothing unless `KUSH_OLD_LOANS=on`
asks for the tree checker's verdict, to compare. Two more fixes were needed
first:
- **Handler state.** For a capturing handler, the check MIR copies the
  handler closure before `HandlerPush` and reads the copy at `HandlerPop`.
  Its capture loans stay live through the handled body.
- **Field writes through a parameter.** A function stores another
  argument's own borrow into a written argument only through a parameter
  lifetime named in the written type. Before, `steal(&mut h1, &h2)` made
  `h1` borrow `h2` itself.

The loan-set checker also runs before suspension lowering now, as the tree
checker's local rules did, so its diagnostics come first.

**Diagnostics.** Tests and `kush reject` examples match on the old wording,
so the checker words each conflict the way the old rule for the same access
did:
- replacing a whole owner, moving it, dropping it (an explicit `drop`, the
  old value of an assignment, or a scope's end, which `CheckInfo::drop_kinds`
  tells apart);
- writing through a reference, using a view, creating an element, range or
  record borrow;
- a closure cell, and a loan lent to a task;
- a storage end, worded by what still holds the loan.

38 tests changed fragments where the first conflict found is a different
access than the old rule's, or where an old lifetime rule now reports first.
Each still rejects. 11 rejection cases became accepting tests for the
relaxations. The contract and reference chapter 6 have the new rows and
rules.

### As built: BORROWCK, third part (the deletion)

The 34 local rules are deleted from `ownership.rs`, and with them
`KUSH_OLD_LOANS`. So is the ancestry walk they alone used:
- `check_owner_access`, `capability_suspended`, `has_live_descendant`,
  `derives_from`, `live_scalar_capture`, `field_access_isolated`,
  `check_write_through_reference` and the `*_loan_at` helpers;
- the backward liveness pass over view locals (`loan_liveness`, about 440
  lines);
- the disjointness helpers for split labels, field paths and index steps.

`check_view_creation` became `check_view_upgrade`, which keeps only the
type-level rule that a shared view cannot give an exclusive one.
`ownership.rs` went from 8537 to about 7400 lines.

What stays in `ownership.rs`:
- moves, drops and linearity;
- the lifetime rules that check a returned or stored borrow against a
  declared lifetime, and the scoped-closure and task capture rules;
- the provenance they read (`view_sources`, `record_sources`, labels).

FND-REF-POSITIONS and FND-REF-CLEANUP replace those with region slots.

`kush check` on the example projects (dev build, 2026-11-29 evening, a
loaded machine): kernel about 460 ms without the loan-set checker and 650
ms with it, tactics 560 and 690 ms.

## 6. What falls out

1. **Parent and child.** The ancestry walk is not needed. A child holds its
   parent's loans, and the parent is "suspended" because accessing it
   conflicts with the child's live loan. It is restored at the child's last
   use, because the loan then dies.
2. **Disjoint splits.** No sibling rule is needed. `split_at_mut<'a>(&'a mut
   [E], i64) -> (&'a mut [E], &'a mut [E])` returns two values holding the
   same loan. Values never conflict with each other, only accesses with loans.
   User code cannot produce such a pair: `(x, x)` moves `x` twice, and
   `(&mut x[..], &mut x[..])` makes two overlapping loans that are live
   together. Only the trusted builtin can.
3. **Fields.** Structurally disjoint fields are disjoint word ranges.
   Element borrows are disjoint where the facts proved the indices distinct.
4. **Branches and recursion.** A loan set joins at merges, so a branch-selected
   result holds both A and B. A recursive function is checked against its own
   signature, so the summary fixed point of `recursive_lifetimes.rs` is not
   needed, except to infer bounds (R4).
5. **Arguments held through the call.** An argument is live until the call
   returns, so `consume(view, { owner = replacement; 0 })` conflicts with no
   special case.
6. **Closures.** A closure's capture slot holds the loans of what it captured.
   The closure keeps them live while it is itself live, and it can escape as
   far as that slot allows. FND-BORROWCK keeps today's scoped-closure rules,
   which are in the type checker. FND-CLOSURE-BORROW lifts them on top of this
   slot.
7. **Tasks and suspension.** `Task.scope(body)` is a call, so loans in the
   body's capture slot live through the scope. `spawn` takes a child whose
   capture slot must outlive the scope's lifetime parameter. A loan of a
   body-local value fails that universal check, which is today's rule ("only
   views from outside the scope"). At a `Suspend` point, a live loan rooted at
   a local of the suspendable body is an error, since that local moves into
   the state machine. A loan of outer storage is allowed. Task suspension is
   stackful and needs no rule.

## 7. The contract's traces

| Trace | New checker |
| --- | --- |
| owner → two shared borrows → drop first → mutate owner → use second | the second's loan is live at the write: **reject** |
| shared parent → derived child by assignment → drop parent → use child | a view owns nothing, so dropping it is not an access: **accept**. Today rejects: decision R3a |
| shared parent and child → child's last use → parent drop → owner write | no live loan: **accept** |
| exclusive parent → exclusive child → access parent → use child | the parent access conflicts with the child's loan: **reject** |
| same, child's last use first | the loan is dead: **accept** |
| exclusive root → two proven-disjoint field or split children → writes; replacing the root while one is live | disjoint paths, or values sharing a loan: **accept**; the replacement conflicts: **reject** |
| stored `&mut` passed twice to one call | two moves, or two live overlapping reborrows: **reject** |
| borrowed record → field-reordering coercion → retained leaf → owner replacement | the coercion maps slots by field name, so the loan stays with its leaf: **reject** |
| borrowed container → clear or replace payload → extracted live leaf | the leaf's slot keeps its own loan: the leaf stays valid, and the owner stays borrowed |
| branch-selected return, origins A and B | the join holds both: both roots stay borrowed |
| explicitly long annotation, block-local root | a local loan in a universal slot: **reject** |
| `w = s.m(&a[..])`, `m<'a>(&'a mut Self, &'a [T]) -> &'a [T]`, then read `s`, then use `w` | only the shared slot of `w` holds the loan, so it acts shared: **accept**; a write, `&mut`, move or replace of `s`: **reject** |
| temporary owner in a skipped operand | the CFG never reaches its `Ref`: no loan |
| early exit after a temporary, or a handler or task capture | `Drop` on the exit edges, and the universal checks on captures |

## 8. Steps

Each step keeps the whole suite and `check-reference.py --native` green.

1. **REF-TYPE-CTOR** (FND-REF-TYPE): `Type::Ref(Borrow, p)` with `Elements`
   and `Text` pointees, plus the helpers. This is behavior-preserving.
   **Done when** no `Slice`, `SliceMut`, `Str`, `StrMut` or `RefMut` variant
   remains and the suite is unchanged.
2. **REF-TYPE-SLOTS** (FND-REF-TYPE): compute region slots and `FnSig` beside
   the old tables. Under `KUSH_CHECK_SLOTS=1`, assert that they state the same
   relations as `BorrowSig`, `parameter_lifetimes` and `field_lifetimes`.
   **Done when** the suite passes with the check on.
3. **BORROWCK-MIR** (FND-BORROWCK): the check MIR of section 4, built before
   `suspend::lower`, and dumped by `kush mir --check FILE`. **Done when** it
   builds for every function in the suite and the dumps have text tests.
4. **BORROWCK-LOANS** (FND-BORROWCK): section 5's dataflow and conflicts,
   under `KUSH_BORROWCK=shadow`, which reports every function where its
   verdict differs from `ownership.rs`. **Done when** there are no
   disagreements apart from the R3 relaxations, and each trace in section 7
   is a test that runs both checkers. Diagnostics keep today's wording where
   tests and `kush reject` examples match on it.
5. **BORROWCK-SWITCH** (FND-BORROWCK): the new checker decides loans. The old
   loan rules stay as the shadow oracle for one step. Moves, drops and
   linearity stay in `ownership.rs`.
6. **REF-POSITIONS** (FND-REF-POSITIONS), one commit per position:
   - erase lifetime names from instance keys, which turns on generics
     (`pick::<&str>`);
   - tuples;
   - enum payloads, `Box`, `Vec` and unions, with `Annotated` going;
   - closures' capture slot (shared with FND-CLOSURE-BORROW);
   - task results.

   **Done when**, for each position, its rejections are deleted and its
   `kush reject` examples become `kush eval` examples.
7. **REF-CLEANUP** (FND-REF-CLEANUP): delete the following:
   - the ancestry walk and the loan half of `ownership.rs`;
   - `BorrowSig`, `reference_labels` and `parameter_lifetimes`;
   - `recursive_lifetimes.rs` and `local_lifetimes.rs`;
   - the label environments of `variance.rs` (its variance table stays).

   Then merge `lifetimes.md`, `borrowed-records.md`, `borrowed-text.md`,
   `slices.md` and `borrowing-extensions.md` into reference chapter 6 and
   `docs/history/`.

Steps 1-2 and 3 are independent. Steps 4-5 need both.

## 9. Decisions (user, 2026-11-29: every recommended option)

- **R1. Where lifetimes live.**
  - *Recommended:* region slots beside an erased `Type` (section 3). The slot
    list is a function of the type, so every position gets regions from one
    definition, and the `Copy` `Type` keeps its equality and interning.
  - *Alternative:* a region inside `Type::Ref`, as in Rust. Every `expected ==
    actual` comparison in the checker (about 440, plus every map keyed by
    `Type`) would then need an
    erase-then-compare, and interning would split instances per region.
- **R2. The borrow-check model.**
  - *Recommended:* origins as loan sets, with a forward dataflow (Polonius).
    It is precise for a loan returned on one branch and replaced on another
    (NLL's "problem case 3"), and it matches the contract's wording ("a set of
    possible origins"), so trace mapping stays direct.
  - *Alternative:* NLL, where regions are sets of points. That is a smaller
    solver, but strictly less precise, and it has no natural home for the
    downgrade rule of BORROW-EXCL-VIEW-READ.
- **R3. Relaxations at the switch.** These are the only places where the new
  checker accepts what today's rejects. The contract says not to relax them
  silently:
  - (a) dropping a shared parent view while a derived child is live (the
    second trace);
  - (b) reassigning a view local, which today is single-assignment;
  - (c) last-use release for `&T` and `&mut T` locals, not only slice views.

  *Recommended:* accept all three. None of them lets an access overlap a live
  loan. Each gets a test, and the contract's row is updated.
- **R4. Inferred bounds.** Today a missing outlives bound between a parameter
  lifetime and the result lifetime is inferred from the body, for every
  function.
  - *Recommended:* the E1 split. Private free functions infer bounds, and the
    result's lifetime when it is ambiguous, with one fixed point per call-graph
    SCC. Methods and exported functions declare them, which keeps an API from
    depending on its body (and helps SEMVER-CONTRACTS). REF-TYPE-SLOTS counts
    the signatures that would need a written bound, and the same commit adds
    them.
  - *Alternative:* keep inference for every function.
