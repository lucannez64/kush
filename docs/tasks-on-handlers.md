# Tasks on handlers (design, E5)

Status: **accepted** with decisions T1-T5 (section 8, user, 2026-11-27).
Plan node FND-TASKS-ON-HANDLERS, steps TASKS-BENCH to TASKS-DELETE. Decision E5 of
[foundations-review.md](foundations-review.md) (user, 2026-11-24): tasks
(`Task.scope`, `spawn`, `yield`, `join`, `cancel`) move to std on top of
handlers, and `suspend` becomes a handled effect. This document says what that
needs, because today's handlers cannot carry it.

## 1. Today

Two mechanisms suspend a computation, and they share nothing.

**Tasks** ([async.md](async.md)) are stackful coroutines in the C runtime:

- `kush_task_*` in `runtime/kush.c` (19 entry points: spawn, yield, join,
  scope begin/end, cancel and its propagation, generations, handles) on
  `ucontext`, 256 KiB stacks with a guard page, one scheduler and one epoll
  reactor per OS thread.
- The evaluator runs one OS thread per task (`mir/machine/tasks.rs`, 735
  lines).
- The checker owns the rules in `executable/concurrency.rs` (862 lines),
  plus about 90 sites in `ownership.rs`: a `Task<T>` cannot escape its
  scope, `spawn` only lexically in a scope lambda, children may borrow
  views the scope captured from outside, linear results need explicit joins.
- Because a task has its own stack, **anything** can be live across a
  suspension: borrows, views, `return`/`?` after a yield, calls through
  function values and trait objects. std relies on that: `std.web` runs a
  task per connection, holding views and calling handler closures across
  `wait_ready`.

**Handlers** ([effect-handlers.md](effect-handlers.md)) are compiled by a
CPS / state-machine transform (`suspend.rs`, 4,122 lines, plus `implicit.rs`):

- A continuation is a closure over the values live at the perform.
- Hence the limits: no borrow across a perform (one narrow exception), no
  `return`/`?`/outer `break` after one, no capture through function values,
  trait objects, `Task.scope` or vector callbacks, and nested non-tail
  handlers. Every called function on the path needs a resumable entry.
- The token is linear and **cannot outlive the handler**: it cannot be
  stored in a value that leaves the handler clause.

A scheduler written as a handler must do exactly what the second list
forbids: keep the continuations of many suspended tasks in a queue and
resume them later, from another clause, with arbitrary code (and borrows)
live in each. So E5 cannot be "rewrite `Task.*` in std with today's
`handle`". It needs a handler whose continuation is a suspended **stack**.

## 2. The model

**Fiber handlers.** A third lowering of `handle`, next to tail-resumptive
and CPS:

```text
handle Suspend: Request -> Reply with fiber fn(request: Request, k: Resume<Reply, T>) -> T ! {..} {
    ...
} {
    body
}
```

- The body runs on its own stack (a fiber). Entering the `handle` creates
  the fiber and switches to it.
- `perform Suspend(r)` anywhere in the body's dynamic extent, through any
  call (function values and trait objects included), switches back to the
  handler's stack and calls the clause with `r` and `k`.
- `k: Resume<Reply, T>` is a first-class, **linear**, one-shot value: the
  suspended fiber. Unlike today's token it may be stored in a vector or a
  record, returned and passed on. It must eventually be consumed exactly
  once:
  - `Resume.resume(k, reply)` switches to the fiber. The resumer runs again
    when the fiber performs or finishes, and gets `Step.Performed(request, k2)`
    or `Step.Finished(t)`. This is the shallow form (as in OCaml's
    `Effect.Shallow` and WasmFX); a scheduler is a loop over it.
  - `Resume.discontinue(k)` unwinds the fiber with the panic machinery
    (docs/panic-unwinding.md): its frames free what they own, linear values
    run their unwind cleanup, and the stack is released. This is what
    cancelling a suspended task means.
- Nothing is restricted across a perform: it is a stack switch, so borrows,
  views, `return`, `?` and calls through values behave as across a call.
  This is the task semantics of today, generalized.

**Tasks in std.** With that, `std.task` holds the scheduler:

- `suspend` becomes the declared operation `Suspend` (keeping the row name
  `suspend`). `Task.yield`, `Task.join` and `sys.wait_ready` perform it with a
  request (`Yield`, `Join(id)`, `Wait(fd, events, deadline)`).
- `Task.scope(f)` and `Task.catch(f)` install the scheduler's handler, or
  join the innermost one, and run `f` as the root fiber.
- `Task.spawn(g)` performs `Spawn(g)`: the scheduler creates a fiber for
  `g`, keeps its `Resume` in the ready queue and returns a handle.
- The run queue, join waiters, cancellation bits and their propagation,
  generations and slot reuse, and the reactor are Kush code. The reactor is
  `epoll` and timer syscalls in `std.sys`.
- `main` and each OS thread get a root scheduler from the runtime prologue,
  so `main` can still `wait_ready` without a scope.

**What stays in the compiler.** The static rules that make tasks safe
(scope confinement of `Task<T>`, lexical spawn, borrowed captures from
outside the scope, linear results) are about lifetimes the type system
cannot express yet (section 1 of the review, lifetime-bounded closures). Two
options, decision T3:

- **T3-A (recommended):** keep `Task.scope`/`spawn`/`join`/`cancel` as
  checked surface forms whose code is std. The checker's rules stay; only
  the runtime moves.
- **T3-B:** a scope token with a lifetime (`Scope<'s>`, as Rust's
  `thread::scope`) and closures bounded by `'s`, all in std. This needs
  lifetime-bounded closures first and changes every program that uses
  tasks.

## 3. Why programs observe the same thing

- **Scheduling contract** (async.md rules 1-7): the std scheduler is the
  same FIFO ready queue and the same spawn, yield, join and scope order, so
  the deterministic interleaving is unchanged. The existing task tests
  (`task_*`, `web_reactor`, `linear_task_results`, threads) are the oracle.
- **Cancellation** stays cooperative: `Task.cancel` sets a bit and the task
  observes it at `yield`/`check_cancel`/`wait`. `discontinue` is used only
  for a fiber that can no longer be resumed (a scope abandoned by a panic),
  which today aborts or unwinds the same frames.
- **Handlers seen by a task** (D3 of one-handler-model.md): today a child
  inherits the innermost contiguous run of copyable frames at the spawn.
  Under E4 a declared operation is an implicit capability parameter, so a
  spawned closure captures the capabilities of its lexical context, which
  is the same set in every program that does not panic today. The rule
  becomes "a task sees the handlers its body captured", with no run-time
  "did not inherit" panic. Decision T4.
- **Panics** cross a fiber like a task today: an unwinding panic in a fiber
  finishes it; `join` re-raises it in the joiner.

## 4. What changes for users

- Nothing in the surface API under T3-A. Under T3-B, every `Task.scope`
  body takes a scope parameter.
- New: user code can write its own fiber handlers: generators that keep
  borrows across `yield`, actors, alternative schedulers, deterministic
  test schedulers. This is the gain E5 is for.
- `suspend` in rows is unchanged; a function that suspends still needs it,
  and a `handle Suspend` discharges it like any declared operation.

## 5. Representation

- A fiber is a stack (mmap, guard page, size as today's task stacks, pooled)
  plus a control block: saved registers, parent fiber, and the result or
  pending request slot.
- `Resume<A, T>` is one word, the control block address. Linear, not
  `Send` (a fiber never leaves its OS thread, as tasks today).
- Switching is the existing hand-written swap, not `ucontext`
  (`swapcontext` saves the signal mask with a syscall). A switch saves the
  callee-saved registers and the stack pointer: about ten instructions.
- The evaluator gets fibers for free: its call stacks are already explicit
  per task (`mir/machine.rs`), so a fiber is one more stack, and the
  thread-per-task model and its I/O buffering go away.

## 6. Lowering

- `handle ... with fiber fn` lowers to a runtime call `kush_fiber_new(entry,
  env)` and a first `resume`. The body becomes a closure (as `Task.scope`
  lambdas are today), so no CPS transform runs for it.
- `perform Op` for an operation whose capability is a fiber handler is
  `kush_fiber_suspend(request)`: it stores the request and switches to the
  parent. The capability (E4) says which kind of handler it is, so the
  other two lowerings are unaffected.
- `Resume.resume`/`discontinue` are runtime calls. `discontinue` sets the
  fiber's panic word and resumes it, so the unwinding that exists today
  does the rest.
- Stack overflow in a fiber hits its guard page, as tasks today.

## 7. Steps (plan sub-nodes)

1. **TASKS-BENCH.** A task benchmark before anything moves: yield ping-pong
   between two tasks, spawn and join of 100k tasks, a reactor echo over a
   socket pair. It sets the budget (decision T5).
2. **FIBER-RUNTIME.** `kush_fiber_*` in the C runtime (new, switch,
   suspend, resume, discontinue, pooled stacks), and evaluator fibers.
   Unit tests in C and through the evaluator.
3. **FIBER-HANDLERS.** Surface (`with fiber fn`, `Resume<A, T>`, `Step`),
   checker rules (linear `Resume`, not across threads, no fiber perform
   across a thread boundary), MIR and native lowering, docs in
   effect-handlers.md and the reference chapter on effects, with
   `kush reject` examples for the limits.
4. **STD-SCHEDULER.** `std.task` scheduler, cancellation propagation, slot
   generations, `std.sys` epoll and timers, reactor. Tested against the
   C runtime with both in the tree.
5. **TASKS-SWITCH.** `Task.*` and `suspend` go through std; the existing task
   tests must pass unchanged on both backends. Benchmarks against step 1.
6. **TASKS-DELETE.** Remove `kush_task_*`, the evaluator's task threads, and
   the inheritance rule of D3 (replaced per T4).
7. Later, if T3-B: lifetime-bounded scope tokens, then the checker's task
   rules move to types.

Steps 1 and 2 are useful whatever the decisions below. Step 3 is the
language change.

### As built: FIBER-RUNTIME

- Context switch: on x86-64 a context is a saved stack pointer and
  `kush_switch` (a naked function) saves six registers and the SSE and x87
  control words. The C task scheduler uses it in place of `swapcontext`,
  whose signal-mask system calls were almost all of a task switch:
  `benchmarks/tasks` went from 921 to 32 ns per yield and 2,418 to 100 ns
  per spawn and join. Other targets keep `ucontext`.
- `kush_fiber_new(wrapper, code, env, result_size)`, `kush_fiber_resume`
  (0 suspended, 1 finished), `kush_fiber_suspend(request) -> reply`,
  `kush_fiber_request`, `kush_fiber_result`, `kush_fiber_free`,
  `kush_fiber_discontinue`. Requests and replies are one word; wider values
  go through memory the lowering owns.
- A fiber belongs to the task that made it and is resumed only from it.
  It has its own handler chain and multishot continuation stack, and the
  task records the fiber running in it, so task switches inside fibers
  work. A fiber may suspend only with the task scopes, catch bodies and
  no-unwind regions that were open when it was resumed (otherwise: panic).
- A fiber is an unwinding boundary: a panic in it unwinds to its entry and
  is raised again in the resumer. `discontinue` resumes a suspended fiber
  with a flag that makes its suspension panic, which unwinds its frames;
  a fiber that never ran has its closure environment dropped. Without
  unwinding support that panic aborts.
- Limit: a capturing one-shot handler installed outside a fiber answers as
  missing inside it (its frame belongs to another handler chain), as it
  does in another task.
- Tests: `tests/fiber_runtime.rs` drives the C API from a C harness. The
  evaluator gets fibers with FIBER-HANDLERS, the first code that makes them.

### As built: FIBER-HANDLERS

The surface is a fiber value rather than a `handle ... with fiber fn`
clause (user, 2026-11-27: "go with the Fiber value surface"). It is the
shallow form of T2 with the continuation kept inside an owned value:

- `Fiber<A, R, once fn() -> T ! {e}>` is an opaque record (a foreign
  resource whose release is `kush_fiber_drop`). `Fiber.new::<Op>(body)`
  makes one; `Fiber.start(&mut f)` and `Fiber.resume(&mut f, reply)` run it
  to its next `perform Op(a)` or to its end and return
  `std.fiber.FiberStep<A, T>` (`Performed(a)` or `Finished(t)`). Reference:
  chapter 8, "Fibers".
- In place of the linear `Resume`, the `Fiber` itself is the suspended
  continuation. It is affine, not linear: dropping a suspended fiber
  discontinues it (unwinds its frames), and one that never started drops its
  body. A scheduler keeps fibers in a `Vec` and resumes them by `&mut`.
- Checker: `Op` is named explicitly and may not be abortive; the body is a
  named function or a lambda with no parameters, performs no other declared
  operation (another handler could end before the fiber is resumed), and
  captures no borrows (a fiber may outlive its frame); `A`, `R` and `T` hold
  no borrows. `Fiber.new` needs `alloc`; `start` and `resume` need the body's
  built-in effects `e`.
- Lowering: the capability pass gives the body, for `Op`, the cell of a
  handler arrow synthesized per handler type (`FiberOp::Cell`). That handler
  stores the request in a slot, calls `kush_fiber_suspend`, and loads the
  reply from the slot address the resumer passed (0 means discontinued, so it
  returns without a value and the suspension's panic unwinds). MIR has
  `TaskOp::Fiber`; native code calls `kush_fiber_new` with the task wrapper
  of the body, and `kush_fiber_step` (start with 0, resume with the reply's
  address; misuse is a catchable panic), then `kush_fiber_request` or
  `kush_fiber_result` to build the `FiberStep`.
- Evaluator: a fiber is a task record (`fiber: true`) run in place of its
  resumer; a perform of the fiber cell suspends it with the request as its
  exchange. Dropping a suspended fiber (EVAL-FIBER-DISCONTINUE) marks it,
  makes the dropping task its waiter, and runs it in a nested run: its
  suspension raises a panic that unwinds its frames, its end wakes the
  dropper, and the nested run ends when the dropper is current again
  (`Machine::stop_at`). No task switch is allowed on the way, as in other
  nested runs.
- A fiber may be resumed by any task of the OS thread that made it (it
  runs in the task that resumes it). A thread body cannot capture or return
  one; the runtime also checks the thread.
- Not done here: moving `Task.*` onto fibers (STD-SCHEDULER, TASKS-SWITCH).

### As built: STD-SCHED-CORE (first part of STD-SCHEDULER)

- `std.sched` (`crates/kush/std/sched.kush`) is the scheduler loop in Kush:
  `run(root)` resumes fibers of type `Job = Fiber<Request, i64, once fn() ->
  i64 ! {io, alloc}>` from a FIFO ring of slots; tasks perform
  `Sched: Request -> i64` with `Yield`, `Spawn(Job)` or `Join(handle)`. The
  order is rules 2-5 of async.md. A handle is a slot and its generation; a
  joined task's slot is reused, and assigning the new fiber into it drops the
  finished one (its stack is freed). Tests: `tests/std_sched.rs`.
- STD-SCHED-CANCEL and STD-SCHED-PANIC:
  - Requests `Cancel(handle)` and `CheckCancel`, and a `Reply` enum
    (`Value(i64)`, `Cancelled`, `Panicked`).
  - Each slot records its parent's handle. A cancel marks the target and
    its unfinished descendants; a task that finishes marked is joined as
    `Cancelled`.
  - The loop resumes with `Fiber.try_start`/`Fiber.try_resume`
    (`kush_fiber_try_step`, status 2 for a panic). A task's panic is its
    outcome: the joiner's `join` raises it again, and `run` raises the panic
    of a task nobody joined once no task is ready.
- STD-SYS-EPOLL:
  - `std.sys` gained `dup`, `epoll_create`, `epoll_add` (EPOLLONESHOT,
    tagged with the task's slot), `epoll_del` and `epoll_wait` (one event
    per call, `tag * 256 + events`, -1 for none), as C shims next to
    `kush_sys_wait_ready`.
  - Request `Wait(fd, events, timeout)`: the task's slot goes to state 3
    (4 when shielded) with its own dup of the descriptor and a deadline. As
    in the C reactor, `run` checks the set every 64 turns while tasks are
    ready, and sleeps until the nearest deadline when none is. Cancel ends
    an unshielded wait with ECANCELED. Expired deadlines wake nearest first,
    found by scanning the slots (a heap can come with STD-SCHED-FAST).
  - Cost without waits (benchmarks/tasks, LLVM): a yield 45 to 46 ns, a
    spawn and join 143 to 147 ns (Cranelift 188 to 200). Calling a
    `ring_push` helper on the yield path cost about 2 ns, so the hot paths
    write the push out; packing `Wait` to two fields keeps a request at
    three words, though a one-field `Wait` measured the same.
  - The evaluator has no epoll: its sets are lists of registrations polled
    with `eval_poll` every millisecond, and a dup is an alias of the
    original descriptor (the evaluator's tables, such as a listener's
    accepted queue, are keyed by descriptor), which only the epoll calls
    and `close` take.
  - `std.net` and `std.time.wait_ms` still suspend through `Task`; they move
    to `Sched` when `suspend` does (TASKS-SWITCH).
- What the language lacked on the way, and how this works around it:
  `Vec.pop` is not available (the free list keeps a count), and a body's row
  must match the `Job` row exactly (fiber types are not covariant in the
  body's effects), so every task body is written `! {Sched, io, alloc}`.
- Open for TASKS-SWITCH, where the checked `Task.*` forms lower to this
  scheduler (to be settled before that step):
  - tasks of different result types in one queue: the compiler would make
    each task's fiber a `once fn() -> Unit` wrapper that moves the result
    into the `Task<T>` handle (T3-A);
  - a task body may borrow views from outside its scope and perform the
    declared operations it captured, which `Fiber.new` rejects: the
    compiler-made task fibers would skip those two checks, since the scope
    rules already confine the task;
  - a yield inside a fiber the task runs (a generator) has to suspend the
    whole task: `suspend` would target the task's fiber, carrying the
    nested fibers along, as the C runtime's tasks do today;
  - `main` and each thread would run as the root task of a scheduler from
    the runtime prologue.

### Decisions for TASKS-SWITCH (user, 2026-11-28)

The user accepted the recommended option for each of the four points above
("do 2. with recommended"). All four follow T3-A: the checked `Task.*`
forms stay in the compiler, the scheduler is `std.sched`.

- **D1, results of different types.** The compiler makes each task's
  fiber from a wrapper `once fn() -> Unit` that runs the body and moves its
  `T` into a result buffer the `Task<T>` handle owns (allocated at the
  spawn, as `kush_task_spawn` does today). The queue holds one fiber type.
  `Task.join` asks the scheduler to wait, then the compiler reads the
  buffer; a cancelled task leaves it empty (`TaskExit.Cancelled`).
- **D2, borrows and captured operations.** Task fibers made by the compiler
  skip two checks of `Fiber.new`: borrowed captures, and declared operations
  other than its own. The scope rules already make both safe: a `Task<T>`
  cannot leave its scope, `spawn` is lexical, and the scope joins every
  child before it returns. So what a task borrows from outside the scope,
  and the handlers it captured (T4), outlive it. Fibers that user code
  makes keep both checks.
- **D3, a yield inside a nested fiber.** `suspend` stays a built-in row bit,
  and its perform goes to the *task's* fiber, not the innermost one. The
  runtime switches from the innermost stack straight to the scheduler and
  keeps the chain of nested fibers linked, so resuming the task resumes that
  innermost stack, as the C tasks do today. A user fiber's body may keep
  `suspend` in its row, as now.
- **D4, the root task.** The runtime prologue runs `main`, and each thread's
  body, as the root task of a `std.sched` scheduler made for that OS thread.
  `Task.scope` no longer makes a scheduler: it records its children and
  joins them through the thread's scheduler at its end.
- **Speed (T5).** A task's `suspend` perform lowers to the runtime call
  itself: no synthesized handler arrow, and a one-word request (the kind in
  the low bits, the payload above) that the scheduler reads without
  building a `FiberStep` in memory. Spawn takes the stack from a per-slot
  cache. TASKS-DELETE still waits for the T5 budget
  (benchmarks/tasks/README.md).

Order of work: the remaining STD-SCHEDULER nodes (STD-SCHED-CANCEL,
STD-SCHED-PANIC, STD-SYS-EPOLL, EVAL-FIBER-DISCONTINUE), then TASKS-SWITCH
in three steps:
1. D3 and the one-word `suspend` in the runtime.
2. D1 and D2 in the compiler, with `Task.*` lowered to `std.sched` behind a
   flag, both paths tested.
3. D4, then the default switches over.

### As built: TASKS-SWITCH

- Step 1, the protocol (runtime/kush.c, "the scheduler protocol"). The C
  task runtime is split in two. The task side keeps the mechanism: stacks,
  result buffers, scope lists, handlers, catch and no-unwind depths. The
  scheduler keeps the policy: the ready queue, join waiters, cancellation,
  the reactor. A task asks with one word, the kind in the low 3 bits and a
  slot above: YIELD, JOIN, CANCEL, WAIT (its descriptor, events and timeout
  are in the task), FINISH, and EXIT at the root's end. The reply is one
  word (a wait's events, or minus the errno). A spawn does not switch: the
  child goes on the parent's spawned list, which the scheduler queues at
  the parent's next request, where a direct push would have put it (since
  STD-SCHED-FAST a per-thread spawn FIFO, see below).
  Switching from any stack of the task, nested fibers included, to the
  scheduler is D3, as before. The C policy is `kush_policy_loop`.
- What it cost (benchmarks/tasks, LLVM): a yield stays 31 ns, a spawn and
  join 90 to 98 ns, a scope join 82 to 89 ns, the echo unchanged. Part of
  the protocol's cost was paid back by wrapping the ready ring with a mask
  instead of `%`, and by inlining `kush_task_init` and the ring push.
- Step 2, the policy in Kush. `std.sched.task_loop` follows
  `kush_policy_loop` request for request: the same queue order,
  cancellation depth first in spawn order (`kush_sched_child` walks the C
  scope lists), and expired deadlines woken newest wait first, as the C
  reactor's list does. It reaches the mechanism through std-only foreign
  calls (`kush_sched_switch`, `kush_sched_switch_spawned`, ...). With
  `KUSH_TASK_SCHEDULER=std`, a program that checks and uses tasks is
  checked again with std.sched loaded (`Program::with_std_module`); fibers
  in a std.sched nobody imports do not count as the program using tasks.
  A native program with tasks then calls `kush_sched_install(task_loop)`
  first thing in `kush_entry`, and the runtime runs that loop on each
  thread's scheduler stack. EXIT lets it free its vectors, so allocation
  checks still balance. Instead of D1's fiber wrapper, the task keeps the C
  result buffer it already had; D2 needs nothing, since no `Fiber.new` is
  involved.
- Both paths tested: the suite passes as is, and with
  `KUSH_TASK_SCHEDULER=std` all but two tests pass. Those two assert exact
  allocation counts of the C path; the loop's vectors add 9.
  `std_sched::builtin_tasks_run_on_the_kush_scheduler` runs task programs
  both ways in the normal suite.
- The loop is not within T5 yet (LLVM; Cranelift in parentheses): a yield
  36 ns against 31 (39 against 29), a spawn and join 118 against 90 (127
  against 90), a scope join 96 against 82, the echo 15.6 against 14.9 µs.
  Bit 3 of a request says whether the task spawned, so the loop asks for
  spawned tasks only then (it was 126 and 183 ns before); a yield sets no
  reply. Listing `kush_sched_switch` for LLVM's runtime inlining did not
  inline it.
- Decision (user, 2026-11-28): the default stays on the C policy until the
  Kush loop is at least as fast as it on every kernel of benchmarks/tasks,
  which is stricter than T5. That work is STD-SCHED-FAST.

- Step 3 (D4 and the default). D4 holds as built: each OS thread's
  scheduler starts at its first request, with `main` (or the thread's body)
  as the root task in slot 0 on its own stack, and a `Task.scope` records
  its children in the C scope lists and joins them with JOIN requests. The
  default is now `std.sched.task_loop`; `KUSH_TASK_SCHEDULER=c` keeps the C
  policy until TASKS-DELETE. A task program is checked twice (the second
  time with std.sched loaded). Two tests pinned the C path's allocation
  counts and now count the loop's six vectors.

### As built: STD-SCHED-FAST (the Kush loop at the C policy's speed)

What closed the gap, in the order it was found (perf stat on
benchmarks/tasks):

- `kush_switch_word`, a context switch that hands the other side a word.
  `kush_sched_switch` ends in a tail call to it, so a task's next request
  returns straight into the loop: the extra call level had cost one
  mispredicted return per switch (yield 36 to 31 ns).
- `kush_sys_epoll_wait` takes up to 64 events in one system call and
  `kush_sys_epoll_event(i)` reads them, as the C reactor does; the loop had
  made one call per event and one more to find none (echo 15.7 to 15.0
  µs).
- `kush_sched_spawned` returns the child times 2 plus a "more follow" bit,
  so a spawn costs one call, not two (since replaced by the spawn FIFO,
  below).
- The yield, spawn and join paths touch only the ring and the join waiters:
  replies are set in the task by `kush_sched_reply` (only a wait reads
  one), whether a task finished or was cancelled is the C task's, and the
  loop keeps one `waits` vector instead of states and shields. That is 6
  allocations for the loop instead of 9.
- `kush_sched_switch` and `kush_sched_spawned` are on LLVM's inlinable
  list; the ring's mask is a local, and its counters wrap.

Result (LLVM / Cranelift, medians of four alternating rounds, Kush loop
against the C policy): yield 31 / 31-32 against 31-32 / 32-33 ns, spawn and
join 93 / 110 against 100 / 115 ns, scope join 90 / 88.5 against 90 / 89
ns, echo 15.23 / 15.62 against 15.24 / 15.45 µs (within the noise).

After the default switched (TASKS-SWITCH step 3), echo was still about 1%
slower. What closed it:

- A waiting task registers its own descriptor copy with epoll (tagged with
  its slot) before it asks, checks its own cancellation, and removes the
  copy when it runs again; both policies only keep the deadline. The Kush
  loop reads a wait with one call (`kush_sched_wait`: timeout and shield in
  one word) and gets the epoll set from `kush_sched_epoll`.
- A count of waiting tasks with a deadline: with none, a poll reads no
  clock and scans no deadlines (the echo's waits have none).
- What only waits use is in one `cold` vector (3 words, then 3 per slot),
  so the loop keeps few values live across a switch; Cranelift had
  spilled more with each new variable. `break` ends the loop at EXIT.
- FINISH and JOIN are tested first. Two children per `kush_sched_spawned`
  call helped the scope join but cost Cranelift's spawn and join more, so
  it stays one per call.

User-space cycles, Kush loop against the C policy (perf stat, three runs
each, 2026-11-28): LLVM yield -6%, spawn and join -9%, scope join +1%,
echo -9%; Cranelift yield 0%, spawn and join -7%, scope join +3%, echo -2%.
The scope join drained 64 children per request with one call each.

What closed the scope join (2026-11-29, measured on hirew with tsar-bomba
off; minimum user cycles of five interleaved runs):

- Spawned tasks go on one per-thread spawn FIFO in C, and a request says
  only that its task spawned (bit 3; `kush_sched_spawned_count` gives how
  many). The ring holds one entry, -n, for the next n tasks of the FIFO,
  and `kush_sched_switch_spawned` runs the next one: a batch of spawns
  costs one call, and each spawned task one switch, as any task. The asking
  task is in bits 34-63 of every request, so after such a switch the loop
  learns which task ran from its request; a task seen for the first time
  (or a join's target that has not run) gets its per-slot state then.
- Cranelift calls the C runtime (`kush_*` imports) directly instead of
  through the GOT (a load and an indirect branch per call), since the
  runtime is always linked into the same image or static library. Other
  imports keep the GOT.
- Tried and dropped: a protocol putting the asking task and the spawn
  count in two 30-bit fields of every request (its decoding cost Cranelift
  7 to 9 cycles per yield), and keeping the waiting count and the ring
  mask in memory (no gain on Cranelift).

Result, Kush loop against the C policy: LLVM yield -2.4%, spawn and join
-8.9%, scope join -5.8%, echo -9.9%; Cranelift yield -2.0%, spawn and join
-4.0%, scope join -0.5%, echo -0.6% (15 runs; the minimum 110.9M against
111.6M cycles).

### As built: TASKS-DELETE

What step 6 deletes, read against what was built. The `kush_task_*` entry
points stayed: they are the mechanism the scheduler drives (stacks, result
buffers, scope lists, handlers, catch depths), so "delete `kush_task_*`"
became deleting the C policy.

- Gone from runtime/kush.c: `kush_policy_loop` and its wait list, the C
  ready ring, the C reactor (`kush_reactor_poll`, `kush_reactor_wake`), the
  C cancellation walk (`kush_task_request_cancel`), the task fields only
  they used (`waiter`, `waiting_io`, the deadline and the list links), and
  `kush_sched_install`. Gone from the compiler: `KUSH_TASK_SCHEDULER`.
- The compiler exports `std.sched.task_loop` as `kush_sched_task_loop` in
  every program with tasks, libraries included (they had no scheduler
  installed before); the runtime calls it, through a weak reference so that
  a program without tasks links. A program that only waits
  (`kush_sys_wait_ready` from `main`, through std.net or std.time) needs it
  too, so a call to that stub also marks the program (`needs_scheduler`),
  which then loads std.sched; such a program does not start the evaluator's
  task records, as before.
- runtime/kush.c's own C harness (tests/fiber_runtime.rs) spawns tasks
  without a compiled program, so it defines a cut-down
  `kush_sched_task_loop` of its own.
- The evaluator's task threads were already gone: since FND-MIR-DEFAULT it
  keeps an explicit record and call stack per task. Its leftover of the D3
  inheritance rule, `inheritable_handlers`, returned no frames and is
  deleted; a task's body reaches handlers through the cells it captured
  (T4).

## 8. Decisions (user, 2026-11-27)

Each recommendation below was accepted: T1 fibers, T2 shallow resumption
for fiber handlers, T3-A, T4 captured handlers, T5 the budget as stated.

- **T1, mechanism.** Fiber handlers: a handled body on its own stack, a
  first-class linear `Resume`. The alternative, extending the CPS transform
  until a scheduler fits, would have to lift every limit in section 1
  (borrows, `return` after a perform, performs through values, tokens
  stored in data), and would still copy live values at each switch.
  Recommended: fibers.
- **T2, continuation form.** Shallow (`resume` returns
  `Step.Performed(request, k)` or `Step.Finished(t)` to the resumer) or deep
  (the clause is reinstalled around the resumed fiber, as Kush handlers
  are today). A scheduler is a loop in the shallow form and needs tail
  calls in the deep form. Recommended: shallow for fiber handlers only;
  the other two lowerings stay deep.
- **T3, where task safety lives.** T3-A (checked surface forms, std code)
  now, T3-B (scope tokens with lifetimes) after lifetime-bounded closures.
  Recommended: T3-A.
- **T4, handlers in tasks.** A task sees the handlers its body captured
  (capabilities, E4), replacing D3's run-time inheritance. Only programs
  that panic today with "did not inherit" change: they are rejected at
  compile time instead. Recommended: yes.
- **T5, cost budget.** Yield and join within 10% of today's runtime, spawn
  and join within 20%, the web reactor benchmark within 5%. Deleting the C
  scheduler waits until the budget is met.
