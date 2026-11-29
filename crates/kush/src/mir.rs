//! The control-flow-graph IR between checking and code generation
//! (docs/mir-design.md, plan node FND-MIR).
//!
//! A [`Body`] is built from one checked function by [`build`]. Its locals
//! keep the checked function's slot numbers, followed by temporaries; its
//! blocks end in explicit terminators. Native code generation lowers every
//! function from its body, after the loop passes of [`optimize`]; a
//! function [`build`] does not cover is a build error.
//!
//! [`text`] gives the stable text form printed by `kush mir FILE`; its
//! parser reads the same form back, and the tests check that the two agree.

pub(crate) mod borrowck;
pub(crate) mod bounds;
mod build;
mod copy_prop;
pub(crate) mod deferred;
mod drop_flags;
pub(crate) mod loops;
pub mod machine;
pub(crate) mod push_shadows;
pub(crate) mod slice_layout;
mod text;
mod verify;

use crate::Span;
use crate::executable::{Executable, Type};
use crate::int::{ArithOp, IntKind, IntOp, Shift};
use crate::lexer::Kind;
use crate::runtime_types::ResultShape;

pub(crate) use build::build;
pub(crate) use verify::verify;

pub(crate) type BlockId = usize;
pub(crate) type LocalId = usize;

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Body {
    pub name: String,
    /// Number of leading locals that are parameters.
    pub parameters: usize,
    /// The checked function's locals, in slot order, then temporaries.
    pub locals: Vec<LocalDecl>,
    pub blocks: Vec<BasicBlock>,
    pub result: Type,
    /// The builtin operations the body calls, by `Callee::Builtin` index.
    pub builtins: Builtins,
    /// The coercions the body applies, by `Rvalue::Coerce` index: the
    /// target type and the representation change.
    pub coercions: Coercions,
}

/// The coercions of a body, by index; the text form declares each one.
#[derive(Debug, Clone, Default)]
pub(crate) struct Coercions(pub Vec<(Type, crate::executable::Coercion)>);

impl PartialEq for Coercions {
    fn eq(&self, other: &Self) -> bool {
        format!("{self:?}") == format!("{other:?}")
    }
}

/// The builtin call targets of a body, by index. The text form declares
/// each one as `builtin N = "<json>";` and reads it back.
#[derive(Debug, Clone, Default)]
pub(crate) struct Builtins(pub Vec<crate::executable::Target>);

impl PartialEq for Builtins {
    fn eq(&self, other: &Self) -> bool {
        format!("{self:?}") == format!("{other:?}")
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct LocalDecl {
    pub ty: Type,
    pub mutable: bool,
    /// Introduced by the builder, not a source binding.
    pub temporary: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BasicBlock {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
    /// Where a panic raised by one of the statements unwinds to. `None`
    /// continues unwinding: nothing is live that needs cleanup.
    pub unwind: Option<BlockId>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Statement {
    pub kind: StatementKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum StatementKind {
    Assign(Place, Rvalue),
}

/// A local, or a run of its words; or, with `deref`, a run of the words
/// the reference in the local points to. Records and enums are flat words,
/// so a nested field is one offset from the start. A deref place always
/// names its field.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Place {
    pub local: LocalId,
    pub deref: bool,
    pub field: Option<Field>,
}

/// The words `offset..offset + width(ty)` of a local.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Field {
    pub offset: usize,
    pub ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Operand {
    Copy(Place),
    Move(Place),
    Constant(i64, Type),
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Rvalue {
    Use(Operand),
    /// Checked arithmetic: overflow, division by zero and out-of-range
    /// shifts panic, as in the tree.
    Unary(UnOp, Operand),
    Binary(BinOp, Operand, Operand),
    /// An integer builtin with a one-word result, from `source` to
    /// `target`: conversions, wrapping and saturating arithmetic, and
    /// arithmetic the checker proved in range (no run-time check).
    Int(IntOp, IntKind, IntKind, Vec<Operand>),
    /// The variant `tag` of a record or enum of type `ty`, from its fields.
    Aggregate(Type, usize, Vec<Operand>),
    /// Allocate a box and move the operand into it.
    BoxNew(Operand),
    /// Move the payload out of a box and free the allocation.
    BoxTake(Operand),
    /// A new `Bytes` holding a copy of a literal.
    Bytes(Vec<u8>),
    /// A task operation on its operands; it may suspend or run other tasks.
    Task(TaskOp, Vec<Operand>),
    /// A handler- or continuation-stack operation on its operands.
    Runtime(RuntimeOp, Vec<Operand>),
    /// A user-allocator or arena operation on its operands.
    Alloc(AllocOp, Vec<Operand>),
    /// A runtime-length inline array operation on its operands.
    Array(ArrayOp, Vec<Operand>),
    /// Whether two records or enums are (with `true`, are not) equal,
    /// field by field.
    StructEq(Operand, Operand, bool),
    /// A word of the buffer header of the vector (operand).
    Buffer(Operand, BufferWord),
    /// Store the second operand as the length word of the vector's (first
    /// operand) buffer header; the result is `Unit` (FND-PUSH-FILL).
    SetLength(Operand, Operand),
    /// Arithmetic whose overflow check is deferred (FND-MIR-DEFERRED): the
    /// wrapped result, with an exact overflow ORed into the sign of the
    /// sticky local.
    Deferred(Deferral, Vec<Operand>),
    /// A computation of a deferred loop's frame (FND-MIR-DEFERRED).
    Loop(LoopOp, Vec<Operand>),
    /// `Vec.map` in place on the vector (operand 0) with the callbacks
    /// (the other operands) applied in order.
    Map(MapOp, Vec<Operand>),
    /// The byte at an index of a `Bytes` handle, proved in bounds (no
    /// run-time check).
    ByteAt(Operand, Operand),
    /// The address of a place: a reference to it.
    Ref(Place),
    /// The address of an element after its bound check: of a slice view
    /// (the operand), or of the vector or inline array at a place.
    ElementAddress(ElementBase, Operand),
    /// Change the representation of a value: inject it into a union, box it
    /// as a `dyn` object, and so on (the body's coercion at this index).
    Coerce(Operand, usize),
    /// A function value: the code of `function`, with an environment
    /// holding `captures` when there are any.
    FnValue {
        function: usize,
        captures: Vec<Capture>,
    },
    /// A view of the elements `start..end` (default: all) of `source`, or
    /// with `text`, a text view of its bytes. `check` tests the range (and
    /// for text, that both ends are scalar boundaries) at run time.
    View {
        source: ViewSource,
        start: Option<Operand>,
        end: Option<Operand>,
        element: Type,
        check: bool,
        text: bool,
    },
}

/// A structured-concurrency operation (the tree path's task expressions).
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) enum TaskOp {
    /// Spawn a task or thread running the owned `once` body (operand 0).
    Spawn {
        result: Type,
        obligation: bool,
        parallel: bool,
    },
    /// Run the owned `once` body (operand 0) in a task or thread scope, or
    /// in a `Task.catch` (a scope that is also a catch boundary).
    Scope {
        failure: Option<crate::runtime_types::ResultShape>,
        catch: Option<crate::runtime_types::ResultShape>,
        parallel: bool,
    },
    Yield,
    CheckCancel,
    /// Cancel the task behind a reference (operand 0).
    Cancel,
    /// Join a task or thread handle (operand 0).
    Join {
        exit: crate::executable::TaskExitShape,
        parallel: bool,
    },
    /// A fiber operation (FIBER-HANDLERS, `executable::FiberOp`).
    Fiber(crate::executable::FiberOp),
}

/// A user-allocator or arena operation (the tree path's constructors).
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) enum AllocOp {
    /// An allocator from its alloc, free and optional realloc callables.
    AllocatorNew,
    /// An allocator context of checked spec `spec` around a state value.
    ContextNew {
        spec: usize,
    },
    /// Another handle on the context behind a reference.
    ContextShare,
    ArenaNew,
    /// An arena with a strategy code.
    ArenaNewWith,
    /// Move a value (operand 1) into the arena behind a reference (0).
    ArenaAlloc,
    /// Move a value (operand 1) into a box from an allocator (0).
    BoxNew,
    /// Copy the payload of the box behind a reference.
    BoxRead,
    /// Move the payload out of a box and release it.
    BoxTake,
    /// An empty vector of `element` from an allocator (0), with an
    /// optional capacity (1).
    VecNew {
        element: Type,
    },
    /// Copy the payload of the arena box behind a reference.
    ArenaBoxRead,
    /// Move the payload out of an arena box and release it.
    ArenaBoxTake,
    /// Drop the payload of a box (operand 0) and store a new one (1) in
    /// it, growing the allocation with `grow` when the new one is wider.
    BoxReuse {
        grow: bool,
    },
    /// Overwrite the payload of the box behind a reference (0) with a
    /// value (1).
    BoxWrite,
    /// A box of a value (0), or the value back in the error variant.
    BoxTryNew {
        shape: ResultShape,
    },
    /// `BoxReuse` with growth that can fail, handing the box (0) back.
    BoxTryReuse {
        shape: ResultShape,
    },
    /// A byte buffer of a capacity (0), or the capacity back.
    BytesTryWithCapacity {
        shape: ResultShape,
    },
    /// `BoxNew` from an allocator (0) that can fail, handing the value (1)
    /// back.
    AllocBoxTryNew {
        shape: ResultShape,
    },
    /// `ArenaAlloc` that can fail, handing the value (1) back.
    ArenaTryAlloc {
        shape: ResultShape,
    },
}

/// An operation on a runtime-length inline array (`DynArray<T, C>` or
/// `[T; n <= C]`): word 0 is the length, then `capacity` element slots.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) enum ArrayOp {
    /// An empty array.
    New { element: Type, capacity: usize },
    /// The array (operand 0) with a value (1) appended; panics when full.
    Push { element: Type, capacity: usize },
    /// An array of a length (0) whose slots hold a copy of a value (1);
    /// panics when the length is out of `0..=capacity`.
    Fill { element: Type, capacity: usize },
    /// The array (0) with the slot at an index (1) set to a value (2);
    /// panics when the index is out of bounds.
    Set { element: Type, capacity: usize },
    /// The pair `(array, element)` of the array (0) without its last
    /// element; panics when empty.
    Pop { element: Type, capacity: usize },
    /// Whether two arrays (0, 1) are (or with `negate`, are not) equal.
    Equal {
        element: Type,
        capacity: usize,
        negate: bool,
    },
    /// Element `index` of the `suffix` last ones of an array (0) of
    /// patterns with `prefix` leading elements.
    Suffix {
        element: Type,
        capacity: usize,
        prefix: usize,
        suffix: usize,
        index: usize,
    },
    /// The middle of an array (0) without its `prefix` first and `suffix`
    /// last elements, as an array of the same capacity.
    Rest {
        element: Type,
        capacity: usize,
        prefix: usize,
        suffix: usize,
    },
    /// The address of element `index` of the `suffix` last ones of the
    /// array behind a reference (0).
    SuffixAddress {
        element: Type,
        suffix: usize,
        index: usize,
    },
    /// A view of the middle of the array behind a reference (0), without
    /// its `prefix` first and `suffix` last elements.
    RestView {
        element: Type,
        prefix: usize,
        suffix: usize,
    },
}

/// An in-place vector map from `source` elements to `target` ones.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct MapOp {
    pub(crate) source: Type,
    pub(crate) target: Type,
    /// The allocation may grow or move for wider elements.
    pub(crate) grow: bool,
    /// For each callback, the function it calls when it is a function
    /// value without captures (native code may inline it).
    pub(crate) functions: Vec<Option<usize>>,
}

/// A run-time call that manages the handler or continuation stack.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) enum RuntimeOp {
    /// The current handler-stack depth.
    HandlerDepth,
    /// Pop handler frames back to a depth (operand 0).
    HandlerRestore,
    /// Install the handler callable (operand 0) for `operation`.
    HandlerPush {
        operation: usize,
        reusable: bool,
    },
    HandlerPop,
    /// The cell of an activation whose handler (operand 0) is a
    /// noncapturing `fn`: it owns nothing, so it needs no frame, and nothing
    /// releases it.
    HandlerCell,
    /// Perform `operation` with a payload and a resume value (operands 0
    /// and 1) through the activation cell in operand 2, whose callable has
    /// signature `handler`. Without a cell (or a zero one) there is no
    /// handler: the perform panics. `helper` performs through a cell that
    /// is a frame, out of line (`ExprKind::DynamicPerform::helper`).
    Perform {
        operation: usize,
        handler: usize,
        helper: Option<usize>,
    },
    /// The address of a fresh stack buffer of `words` words: an abortive
    /// operation's payload lands there.
    AbortBuffer {
        words: usize,
    },
    /// Abort to the frame handling `operation`: store the payload (operand
    /// 0) in its buffer and set the abort word to the buffer's address. A
    /// missing handler panics.
    AbortRaise {
        operation: usize,
    },
    /// Abort to the scope whose payload buffer is operand 0, a nonzero
    /// capability (FND-HANDLERS-ONE-ABORT): store the payload (operand 1)
    /// there and set the abort word to it.
    AbortRaiseAt,
    /// The calling thread's abort word.
    AbortWord,
    /// Clear the abort word.
    AbortClear,
    /// The current continuation-stack mark.
    ContinuationMark,
    /// Release the continuation stack back to a mark (operand 0).
    ContinuationRestore,
}

/// One captured value of a closure.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Capture {
    /// Moved or copied into the environment.
    Value(Operand),
    /// The environment holds the local's address (a call-scoped scalar
    /// capture the closure may read or write in place).
    Address(LocalId),
}

/// What an element address indexes into.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum ElementBase {
    Slice(Operand),
    /// A vector or inline array, by the place holding it.
    Stored(Place),
}

/// What a view looks into.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum ViewSource {
    /// An inline array local: the view aliases its storage when it has a
    /// stable address, and a copy of it otherwise (as on the tree path).
    Array(LocalId),
    /// A `&Bytes`, `&Vec`, `&String`, array value or another view.
    Value(Operand),
    /// The runtime-length array stored at a place: the view aliases its
    /// storage (word 0 is the length, the elements follow).
    DynArray(Place),
}

impl ViewSource {
    pub(crate) fn ty(self, body: &Body) -> Type {
        match self {
            ViewSource::Array(local) => body.locals[local].ty,
            ViewSource::Value(operand) => body.operand_ty(operand),
            ViewSource::DynArray(place) => body.place_ty(place),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Terminator {
    pub kind: TerminatorKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum TerminatorKind {
    Goto(BlockId),
    /// Jump to the target whose value equals the operand, else `otherwise`.
    Switch {
        value: Operand,
        targets: Vec<(i64, BlockId)>,
        otherwise: BlockId,
    },
    Call {
        callee: Callee,
        args: Vec<Operand>,
        destination: LocalId,
        next: BlockId,
        /// `None` continues unwinding.
        unwind: Option<BlockId>,
    },
    Return(Operand),
    /// A `panic(..)`: unwinds to `unwind`, or continues unwinding.
    Panic {
        unwind: Option<BlockId>,
    },
    /// Run the drop glue of the value at `place`.
    Drop {
        place: Place,
        next: BlockId,
        unwind: Option<BlockId>,
    },
    /// End of a cleanup block: continue unwinding into the caller.
    Resume,
    /// Leave the function while an abort travels to its handler: the
    /// result is a dummy and the abort word names the target.
    Abort,
    Unreachable,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Callee {
    Function(usize),
    PrintInt(IntKind),
    /// A builtin operation, by its index in the body's [`Builtins`], with
    /// what a loop pass knows about the call.
    Builtin {
        index: usize,
        hint: CallHint,
    },
    /// A `fn` or `once fn` value.
    Indirect(Operand),
}

/// What a loop pass knows about a builtin call.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum CallHint {
    None,
    /// The call's index operand is below its slice's length
    /// (FND-MIR-BOUNDS), so native code only checks its sign.
    Below,
    /// A `Vec.push` whose vector's length and capacity the two locals hold
    /// (FND-MIR-PUSH-SHADOWS). The call reads them instead of the buffer
    /// header and updates them.
    Shadow(LocalId, LocalId),
    /// A `Vec.push` in a loop copy whose entry checked that the vector has
    /// room for every push of the loop (FND-PUSH-FILL): it stores the
    /// element at the length the local holds and increments it, with no
    /// room test and no header store. The copy's exits store the length
    /// (`Rvalue::SetLength`).
    Fill(LocalId),
    /// An element access a deferred chunk proved in range
    /// (FND-MIR-DEFERRED): no bound check.
    Proved,
}

/// How a deferred operation is checked (`native/deferred.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum DeferMode {
    /// Wrap and record the exact overflow bit in the sticky local.
    Exact,
    /// Wrap; the loop's certificate validates the result.
    Certified,
    /// A certified reduction step `acc = acc +/- e`.
    Accumulate,
}

/// The operation of an `Rvalue::Deferred`: binary on two operands, or
/// negation of one.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Deferral {
    pub mode: DeferMode,
    pub sticky: LocalId,
    /// `None` negates.
    pub op: Option<BinOp>,
}

/// `u` with `|value| <= 2^u`, in terms of a certificate's words.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) enum Bound {
    Constant(u32),
    /// The magnitude word at this index of the certificate's words.
    Word(usize),
    /// The word at this index ORs `v + 2^k` over the values (`k` is the
    /// second field): see `LoopOp::Magnitude`.
    Biased(usize, u32),
    Sum(Box<Bound>, Box<Bound>),
    Product(Box<Bound>, Box<Bound>),
    /// Every prefix sum of a reduction: its entry magnitude word (by
    /// index) and the bounds of its terms.
    Accumulated {
        entry: usize,
        operands: Vec<Bound>,
    },
}

/// A computation of a deferred loop's frame.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub(crate) enum LoopOp {
    /// The operand's magnitude word: `v ^ (v << 1)`, or `v + 2^k` with a
    /// bias `k`. ORed over a chunk, the biased word bounds every value by
    /// `2^k` when they all are in `[-2^k, 2^k)`, at one operation instead
    /// of two.
    Magnitude { bias: Option<u32> },
    /// Where a chunk starting at the counter value (operand 0) stops: the
    /// bound (1), or `CHUNK` steps on if that comes first.
    ChunkLimit {
        comparison: BinOp,
        unsigned: bool,
        step: i64,
    },
    /// Whether an access of a chunk could fall outside its container: from
    /// the start (0) and bound (1), the counter's range, plus each range's
    /// least and greatest offset, against each range's container length
    /// (operands 2..).
    Outside {
        comparison: BinOp,
        ranges: Vec<(i64, i64)>,
    },
    /// Whether every obligation is within the limit, after a chunk from the
    /// start (0) to the end (1) counter value; the bounds' words follow.
    Certificate {
        obligations: Vec<Bound>,
        comparison: BinOp,
        step: i64,
        accumulating: i64,
    },
    /// Whether the views (the operands) rule the chunk out: two of
    /// `overlaps` overlap, or one of `layouts` has another stride than
    /// its own or is over bytes.
    Unsuitable {
        overlaps: Vec<(usize, usize)>,
        layouts: Vec<(usize, i64)>,
    },
}

/// A word of a vector's buffer header.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum BufferWord {
    Length,
    Capacity,
}

impl Body {
    pub(crate) fn operand_ty(&self, operand: Operand) -> Type {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(place),
            Operand::Constant(_, ty) => ty,
        }
    }
    pub(crate) fn place_ty(&self, place: Place) -> Type {
        place
            .field
            .map_or(self.locals[place.local].ty, |field| field.ty)
    }
}

impl Place {
    pub(crate) fn local(local: LocalId) -> Self {
        Place {
            local,
            deref: false,
            field: None,
        }
    }
    pub(crate) fn field(local: LocalId, offset: usize, ty: Type) -> Self {
        Place {
            local,
            deref: false,
            field: Some(Field { offset, ty }),
        }
    }
    /// The words of type `ty` at `offset` behind the reference in `local`.
    pub(crate) fn deref(local: LocalId, offset: usize, ty: Type) -> Self {
        Place {
            local,
            deref: true,
            field: Some(Field { offset, ty }),
        }
    }
}

impl Operand {
    pub(crate) fn place(self) -> Option<Place> {
        match self {
            Operand::Copy(place) | Operand::Move(place) => Some(place),
            Operand::Constant(..) => None,
        }
    }
}

impl UnOp {
    pub(crate) fn kind(self) -> Kind {
        match self {
            UnOp::Neg => Kind::Minus,
            UnOp::Not => Kind::Bang,
        }
    }
    fn from_kind(kind: &Kind) -> Option<Self> {
        Some(match kind {
            Kind::Minus => UnOp::Neg,
            Kind::Bang => UnOp::Not,
            _ => return None,
        })
    }
    const ALL: [UnOp; 2] = [UnOp::Neg, UnOp::Not];
    fn name(self) -> &'static str {
        match self {
            UnOp::Neg => "Neg",
            UnOp::Not => "Not",
        }
    }
}

impl BinOp {
    pub(crate) fn kind(self) -> Kind {
        match self {
            BinOp::Add => Kind::Plus,
            BinOp::Sub => Kind::Minus,
            BinOp::Mul => Kind::Star,
            BinOp::Div => Kind::Slash,
            BinOp::Rem => Kind::Percent,
            BinOp::BitAnd => Kind::Amp,
            BinOp::BitOr => Kind::Pipe,
            BinOp::BitXor => Kind::Caret,
            BinOp::Shl => Kind::Shl,
            BinOp::Shr => Kind::Shr,
            BinOp::Lt => Kind::Lt,
            BinOp::Le => Kind::Le,
            BinOp::Gt => Kind::Gt,
            BinOp::Ge => Kind::Ge,
            BinOp::Eq => Kind::EqEq,
            BinOp::Ne => Kind::Ne,
        }
    }
    fn from_kind(kind: &Kind) -> Option<Self> {
        BinOp::ALL.into_iter().find(|op| op.kind() == *kind)
    }
    const ALL: [BinOp; 16] = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
        BinOp::Eq,
        BinOp::Ne,
    ];
    fn name(self) -> &'static str {
        match self {
            BinOp::Add => "Add",
            BinOp::Sub => "Sub",
            BinOp::Mul => "Mul",
            BinOp::Div => "Div",
            BinOp::Rem => "Rem",
            BinOp::BitAnd => "BitAnd",
            BinOp::BitOr => "BitOr",
            BinOp::BitXor => "BitXor",
            BinOp::Shl => "Shl",
            BinOp::Shr => "Shr",
            BinOp::Lt => "Lt",
            BinOp::Le => "Le",
            BinOp::Gt => "Gt",
            BinOp::Ge => "Ge",
            BinOp::Eq => "Eq",
            BinOp::Ne => "Ne",
        }
    }
}

/// The text name of an integer builtin the IR carries, or `None` for one it
/// does not (those produce an `Option`).
pub(crate) fn int_op_name(op: IntOp) -> Option<String> {
    let arith = |op: ArithOp| match op {
        ArithOp::Add => "add",
        ArithOp::Sub => "sub",
        ArithOp::Mul => "mul",
    };
    Some(match op {
        IntOp::Convert => "convert".into(),
        IntOp::Truncate => "truncate".into(),
        IntOp::Wrapping(op) => format!("wrapping_{}", arith(op)),
        IntOp::Saturating(op) => format!("saturating_{}", arith(op)),
        IntOp::Unchecked(op) => format!("unchecked_{}", arith(op)),
        IntOp::UncheckedShift(Shift::Left) => "unchecked_shl".into(),
        IntOp::UncheckedShift(Shift::Right) => "unchecked_shr".into(),
        IntOp::TryConvert { .. } | IntOp::Checked(..) | IntOp::CharFromCode { .. } => {
            return None;
        }
    })
}

/// The integer builtins the IR carries, for reading the text form.
pub(crate) fn int_op_named(name: &str) -> Option<IntOp> {
    let ariths = [ArithOp::Add, ArithOp::Sub, ArithOp::Mul];
    let mut all = vec![
        IntOp::Convert,
        IntOp::Truncate,
        IntOp::UncheckedShift(Shift::Left),
        IntOp::UncheckedShift(Shift::Right),
    ];
    for op in ariths {
        all.extend([
            IntOp::Wrapping(op),
            IntOp::Saturating(op),
            IntOp::Unchecked(op),
        ]);
    }
    all.into_iter()
        .find(|op| int_op_name(*op).is_some_and(|candidate| candidate == name))
}

/// Every function of the program, as built or with the reason it is not.
pub(crate) fn bodies(program: &Executable) -> Vec<Result<Body, String>> {
    (0..program.functions.len())
        .map(|index| build(program, index))
        .collect()
}

/// `kush mir FILE`: the text form of every body, and a comment naming the
/// first construct of each function the builder does not cover yet.
pub fn dump(program: &Executable) -> String {
    dump_with(program, crate::native::CodegenOptions::default())
}

/// `kush mir FILE [--release] [--backend llvm] ...`: as [`dump`], after the
/// loop passes a native build with `codegen` runs on each body. A default
/// build runs none, so this prints the bodies as built.
pub fn dump_with(program: &Executable, codegen: crate::native::CodegenOptions) -> String {
    let mut out = String::new();
    for (index, body) in bodies(program).into_iter().enumerate() {
        if index > 0 {
            out.push('\n');
        }
        out.push_str(&format!("// function {index}\n"));
        match body {
            Ok(mut body) => {
                optimize(program, &mut body, codegen);
                out.push_str(&text::print(&body));
            }
            Err(reason) => {
                let name = &program.functions[index].name;
                out.push_str(&format!("// fn {name}: not lowered: {reason}\n"));
            }
        }
    }
    out
}

/// The loop passes of docs/mir-design.md section 8 that a native build with
/// `codegen` runs, in `native::lower`'s order: push shadows (LLVM `Speed`),
/// then deferred overflow checks (on by default with LLVM) or else
/// slice-layout versioning (`Speed`), then upper-bound facts (`Speed`).
/// `KUSH_TRACE_SHADOWS` and `KUSH_TRACE_DEFERRED` report as in a build.
pub(crate) fn optimize(
    program: &Executable,
    body: &mut Body,
    codegen: crate::native::CodegenOptions,
) {
    use crate::native::{Backend, Optimization};
    let speed = codegen.optimization == Optimization::Speed;
    let llvm = codegen.backend == Backend::Llvm;
    let defers_overflow = codegen.defers_overflow();
    let wide_multiply = codegen.wide_multiply();
    if speed && llvm {
        let trace = std::env::var_os("KUSH_TRACE_SHADOWS").is_some();
        push_shadows::shadow(body, trace);
    }
    let deferred = if defers_overflow {
        let options = deferred::Options {
            wide_multiply,
            wide_vectors: codegen.native_cpu,
            speed,
            trace: std::env::var_os("KUSH_TRACE_DEFERRED").is_some(),
        };
        deferred::defer(program, body, options)
    } else {
        Default::default()
    };
    if speed {
        slice_layout::version(program, body, &deferred);
        bounds::mark(body);
    }
}

/// What the borrow checker needs beyond the MIR (FND-BORROWCK-MIR,
/// docs/reference-types.md section 4), by position in a check MIR body.
///
/// A check body is built from the checked tree before `suspend::lower`, and
/// no pass rewrites it, so positions stay valid. A position `(block, index)`
/// is before statement `index`, or before the terminator when `index` is
/// the number of statements. The shared MIR types are unchanged, so the
/// backends never see any of this.
#[derive(Debug, Clone, Default)]
pub(crate) struct CheckInfo {
    /// The loan each borrowing statement creates: a `Ref`, a view or an
    /// element address, by the position of that statement.
    pub loans: std::collections::BTreeMap<(BlockId, usize), Loan>,
    /// Locals whose storage ends at a position: a block's end, and every
    /// `break`, `continue` and `return` that leaves their scope.
    pub storage_dead: std::collections::BTreeMap<(BlockId, usize), Vec<LocalId>>,
    /// Suspension points: the block that continues after the handler call of
    /// a `Suspend`, with that point.
    pub suspends: std::collections::BTreeMap<BlockId, Suspension>,
    /// For each suspendable body, the locals bound inside it: a loan on one
    /// of them must not be live across its suspension points.
    pub suspendables: Vec<Vec<LocalId>>,
    /// Loans that one pattern binding creates, to distinct positions of one
    /// value (`[x, ..rest]`): they never conflict with each other.
    pub siblings: Vec<std::collections::BTreeSet<(BlockId, usize)>>,
    /// The checker's element-place identity of each element-address loan
    /// (`ExprKind::PlaceIndex::id`): two elements whose identities
    /// `Function::index_relations` relates are at distinct indices.
    pub index_places: std::collections::BTreeMap<(BlockId, usize), usize>,
    /// Why the `Drop` ending a block drops: an explicit `drop(x)`, or the
    /// old value of an assigned local. Any other drop is a scope's end.
    pub drop_kinds: std::collections::BTreeMap<BlockId, DropKind>,
}

/// Why a check-MIR `Drop` drops, for its diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DropKind {
    Explicit,
    Replace,
}

/// A loan: its kind and the storage it borrows.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Loan {
    pub borrow: Borrow,
    pub path: BorrowPath,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Borrow {
    Shared,
    Exclusive,
}

/// The storage a loan borrows: a local, then projections into it.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BorrowPath {
    pub local: LocalId,
    pub steps: Vec<PathStep>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum PathStep {
    /// Through the reference or view the path so far holds.
    Deref,
    /// The words `offset..offset + words`.
    Field { offset: usize, words: usize },
    /// One element at a dynamic index.
    Index(Operand),
    /// One element at a constant index.
    ConstIndex(i64),
    /// A range of elements (a view), `start..end` (`None`: the whole side).
    /// It overlaps every element and range; the two sides of one
    /// `Slice.split_at_mut` are siblings instead (`CheckInfo::siblings`).
    Subrange {
        start: Option<Operand>,
        end: Option<Operand>,
    },
}

/// One suspension point and the suspendable body it belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Suspension {
    pub point: usize,
    pub body: usize,
}

/// The check MIR of every function of a program checked without
/// suspension lowering ([`crate::executable::check_program_unlowered`]), as
/// text: each body, then its loans, storage ends and suspension points.
/// The loan-set borrow checker on every function of a program checked
/// without suspension lowering (FND-BORROWCK-LOANS): the number checked, or
/// the first rejection.
pub fn loan_check(program: &Executable) -> Result<usize, String> {
    for index in 0..program.functions.len() {
        borrowck::check(program, index)?;
    }
    Ok(program.functions.len())
}

pub fn check_dump(program: &Executable) -> String {
    let mut out = String::new();
    for index in 0..program.functions.len() {
        if index > 0 {
            out.push('\n');
        }
        out.push_str(&format!("// function {index}\n"));
        match build::build_check(program, index) {
            Ok((body, info)) => {
                out.push_str(&text::print(&body));
                out.push_str(&text::print_check(&info));
            }
            Err(reason) => {
                let name = &program.functions[index].name;
                out.push_str(&format!("// fn {name}: not lowered: {reason}\n"));
            }
        }
    }
    out
}

/// Build the check MIR of every function from `from` on (FND-BORROWCK-MIR):
/// the first function it fails for, with the reason.
pub(crate) fn check_all_from(program: &Executable, from: usize) -> Result<usize, String> {
    for index in from..program.functions.len() {
        build::build_check(program, index)
            .map_err(|reason| format!("fn {}: {reason}", program.functions[index].name))?;
    }
    Ok(program.functions.len() - from)
}

/// FND-BORROWCK-SWITCH: the loan-set checker decides loans, on the
/// functions from `from` on of an unlowered program that the tree checker
/// accepted. `KUSH_BORROWCK=off` skips it, to compare with the tree
/// checker's loan rules alone.
pub(crate) fn loan_decide(program: &Executable, from: usize) -> Result<(), crate::Diagnostic> {
    if std::env::var_os("KUSH_BORROWCK").is_some_and(|value| value == "off") {
        return Ok(());
    }
    for index in from..program.functions.len() {
        borrowck::decide(program, index)?;
    }
    Ok(())
}

/// With `KUSH_CHECK_MIR=1`, build the check MIR of the functions from
/// `from` on, as a compile error when one does not build. Called where the
/// checker finishes a program and where staging checks generated code.
pub(crate) fn check_requested(program: &Executable, from: usize) -> Result<(), crate::Diagnostic> {
    if !std::env::var_os("KUSH_CHECK_MIR").is_some_and(|value| value == "1") {
        return Ok(());
    }
    check_all_from(program, from).map(|_| ()).map_err(|reason| {
        crate::Diagnostic::new(
            crate::Span::default(),
            format!("internal error: the check MIR does not build: {reason}"),
        )
    })
}

/// How many functions [`build`] covers, as `(built, total)`.
pub fn coverage(program: &Executable) -> (usize, usize) {
    let bodies = bodies(program);
    (
        bodies.iter().filter(|body| body.is_ok()).count(),
        bodies.len(),
    )
}

/// Build every covered body, check it, print it, parse the text back and
/// compare. Returns the number of bodies checked, or the first failure.
pub fn self_check(program: &Executable) -> Result<usize, String> {
    let mut checked = 0;
    for body in bodies(program).into_iter().flatten() {
        verify(program, &body).map_err(|e| format!("fn {}: {e}", body.name))?;
        let printed = text::print(&body);
        let parsed =
            text::parse(&printed).map_err(|e| format!("fn {}: {e}\n{printed}", body.name))?;
        if parsed != body {
            return Err(format!(
                "fn {}: the text form does not read back\n{printed}",
                body.name
            ));
        }
        checked += 1;
    }
    Ok(checked)
}
