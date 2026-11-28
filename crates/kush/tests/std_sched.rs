//! `std.sched` (STD-SCHEDULER, docs/tasks-on-handlers.md): the task
//! scheduler written in Kush on fibers, through the evaluator and both
//! native backends.
use std::fs;
use std::process::Command;

fn clang_available() -> bool {
    Command::new(std::env::var("KUSH_CLANG").unwrap_or_else(|_| "clang".into()))
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
}

struct Run {
    stdout: String,
    stderr: String,
    success: bool,
}

/// Run `source` with the evaluator (`eval`) or built with `flags`.
fn run(source: &str, eval: bool, flags: &[&str]) -> Run {
    let scratch = kush::native::Scratch::new(&std::env::temp_dir()).unwrap();
    let root = scratch.path();
    fs::write(root.join("main.kush"), source).unwrap();
    let kush = env!("CARGO_BIN_EXE_kush");
    let output = if eval {
        Command::new(kush)
            .current_dir(root)
            .args(["eval", "main.kush"])
            .output()
            .unwrap()
    } else {
        let built = Command::new(kush)
            .current_dir(root)
            .args(["build", "main.kush", "-o", "program"])
            .args(flags)
            .env_remove("KUSH_BACKEND")
            .output()
            .unwrap();
        assert!(
            built.status.success(),
            "{flags:?}: {}\n{source}",
            String::from_utf8_lossy(&built.stderr)
        );
        Command::new(root.join("program")).output().unwrap()
    };
    Run {
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        success: output.status.success(),
    }
}

fn native_builds() -> Vec<Vec<&'static str>> {
    let mut builds = vec![vec!["--release"]];
    if clang_available() {
        builds.push(vec!["--release", "--backend", "llvm"]);
    }
    builds
}

/// The evaluator and every native build print `expected` and succeed;
/// native builds free everything they allocate.
fn agree(source: &str, expected: &str) {
    let evaluated = run(source, true, &[]);
    assert!(evaluated.success, "eval: {}\n{source}", evaluated.stderr);
    assert_eq!(evaluated.stdout, expected, "eval\n{source}");
    for flags in native_builds() {
        let mut flags = flags.clone();
        flags.push("--stats");
        let built = run(source, false, &flags);
        assert!(built.success, "{flags:?}: {}\n{source}", built.stderr);
        assert_eq!(built.stdout, expected, "{flags:?}\n{source}");
        let stats = built
            .stderr
            .lines()
            .find(|line| line.starts_with("allocation-stats: "))
            .unwrap();
        let count = |name: &str| {
            stats
                .split_whitespace()
                .find_map(|part| part.strip_prefix(&format!("{name}=")))
                .unwrap()
                .parse::<i64>()
                .unwrap()
        };
        assert_eq!(count("allocations"), count("deallocations"), "{stats}");
        // Joined tasks' slots are reused: what is live stays small.
        assert!(count("peak-live") < 64, "{stats}");
    }
}

const PRELUDE: &str = "
use std.sched;
use std.sched.Sched;
use std.result.Result;
use std.task.TaskExit;

fn done(exit: TaskExit<i64>) -> i64 ! {} {
    match exit {
        TaskExit.Completed(value) => value,
        TaskExit.Cancelled => -1,
    }
}
";

/// The example of docs/async.md and reference chapter 8, on `std.sched`:
/// the same interleaving as the built-in tasks.
#[test]
fn the_std_scheduler_interleaves_as_the_builtin_tasks() {
    agree(
        &format!(
            "{PRELUDE}
fn worker(id: i64) -> i64 ! {{io, Sched}} {{
    print_i64(id * 10 + 1);
    sched.yield_now();
    print_i64(id * 10 + 2);
    id
}}

fn main() -> Unit ! {{io, alloc}} {{
    let root = sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
        let a = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ worker(1) }}));
        let b = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ worker(2) }}));
        print_i64(done(sched.join(a)));
        print_i64(done(sched.join(b)));
        40
    }}));
    print_i64(root);
}}"
        ),
        "11\n21\n12\n22\n1\n2\n40\n",
    );
}

/// Joins wake their waiter at the tail of the queue; a join of a finished
/// task returns at once; a joined task's slot is reused by later spawns.
#[test]
fn joins_wake_waiters_in_order_and_slots_are_reused() {
    agree(
        &format!(
            "{PRELUDE}
fn slow(id: i64, yields: i64) -> i64 ! {{io, Sched}} {{
    let mut i = 0;
    while i < yields {{
        sched.yield_now();
        i = i + 1;
    }}
    print_i64(id);
    id * 100
}}

fn main() -> Unit ! {{io, alloc}} {{
    let root = sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
        // The joiner of a task that finishes later waits; the join of one
        // that already finished does not.
        let late = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ slow(1, 3) }}));
        let early = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ slow(2, 0) }}));
        let waiter = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
            let value = done(sched.join(late));
            print_i64(value + 1);
            0
        }}));
        sched.yield_now();
        print_i64(done(sched.join(early)));
        let _ = done(sched.join(waiter));
        // A thousand short tasks reuse a few slots.
        let mut sum = 0;
        let mut i = 0;
        while i < 1000 {{
            let task = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
                sched.yield_now();
                3
            }}));
            sum = sum + done(sched.join(task));
            i = i + 1;
        }}
        sum
    }}));
    print_i64(root);
}}"
        ),
        "2\n200\n1\n101\n3000\n",
    );
}

/// Cancellation is cooperative and reaches descendants: a cancelled task
/// sees it at `yield_now`, and finishing after it makes the join
/// `Cancelled`.
#[test]
fn cancellation_reaches_descendants_and_ends_as_cancelled() {
    agree(
        &format!(
            "{PRELUDE}
fn worker(id: i64) -> i64 ! {{io, Sched}} {{
    let mut rounds = 0;
    while !sched.yield_now() {{
        rounds = rounds + 1;
    }}
    print_i64(id);
    rounds
}}

fn main() -> Unit ! {{io, alloc}} {{
    let root = sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
        let a = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ worker(1) }}));
        let b = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
            let c = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ worker(3) }}));
            done(sched.join(c)) * 100
        }}));
        let _ = sched.yield_now();
        let _ = sched.yield_now();
        // Cancels b and the task b spawned.
        sched.cancel(b);
        print_i64(done(sched.join(b)));
        sched.cancel(a);
        print_i64(done(sched.join(a)));
        // A finished or stale handle: nothing happens.
        sched.cancel(a);
        if sched.check_cancel() {{ print_i64(1); }} else {{ print_i64(0); }}
        7
    }}));
    print_i64(root);
}}"
        ),
        "3\n-1\n1\n-1\n0\n7\n",
    );
}

/// A task's panic ends it and is raised in its joiner; one nobody joins is
/// raised by `run` once the others ran. Both reach a catch around `run`.
#[test]
fn a_task_panic_is_raised_at_its_join_or_by_run() {
    agree(
        &format!(
            "{PRELUDE}
fn boom(x: i64) -> i64 ! {{}} {{
    x / (x - x)
}}

fn main() -> Unit ! {{io, alloc, suspend}} {{
    let joined = Task.catch(fn() -> i64 ! {{io, alloc, suspend}} {{
        sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
            let p = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
                let _ = sched.yield_now();
                print_i64(1);
                boom(3)
            }}));
            let q = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
                print_i64(2);
                5
            }}));
            // Raises p's panic here.
            let _ = done(sched.join(p));
            done(sched.join(q))
        }}))
    }});
    match joined {{
        Result.Ok(value) => print_i64(value),
        Result.Err(_) => print_i64(99),
    }}
    let unjoined = Task.catch(fn() -> i64 ! {{io, alloc, suspend}} {{
        sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
            let _ = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ boom(1) }}));
            print_i64(4);
            4
        }}))
    }});
    match unjoined {{
        Result.Ok(value) => print_i64(value),
        Result.Err(_) => print_i64(98),
    }}
}}"
        ),
        "2\n1\n99\n4\n98\n",
    );
}

/// A handle is joined once, by another task, while its task is current.
#[test]
fn a_bad_join_panics() {
    for join in ["done(sched.join(5))", "done(sched.join(0))"] {
        let source = format!(
            "{PRELUDE}
fn main() -> Unit ! {{io, alloc}} {{
    let root = sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ {join} }}));
    print_i64(root);
}}"
        );
        let evaluated = run(&source, true, &[]);
        assert!(!evaluated.success, "{join}: {}", evaluated.stdout);
        assert!(evaluated.stdout.is_empty(), "{join}: {}", evaluated.stdout);
        for flags in native_builds() {
            let built = run(&source, false, &flags);
            assert!(!built.success, "{join} {flags:?}: {}", built.stdout);
            assert!(
                built.stderr.contains("panic"),
                "{flags:?}: {}",
                built.stderr
            );
        }
    }
}

/// STD-SYS-EPOLL: sleeping tasks wake in deadline order while the others
/// run; cancelling a waiting task wakes it with ECANCELED unless its wait
/// is shielded.
#[test]
fn timers_wake_in_deadline_order_and_cancel_stops_a_wait() {
    agree(
        &format!(
            "{PRELUDE}
fn sleeper(id: i64, milliseconds: i64) -> i64 ! {{io, Sched}} {{
    match sched.sleep_ms(milliseconds) {{
        Result.Ok(_) => print_i64(id),
        Result.Err(code) => print_i64(-code),
    }}
    id
}}

fn main() -> Unit ! {{io, alloc}} {{
    let root = sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
        let a = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ sleeper(1, 80) }}));
        let b = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ sleeper(2, 20) }}));
        let c = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ sleeper(3, 60) }}));
        // Forever, until cancelled.
        let d = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
            match sched.wait(-1, 0, -1) {{
                Result.Ok(events) => print_i64(events),
                Result.Err(code) => print_i64(-code),
            }}
            4
        }}));
        // Shielded: cancelling it does not stop the wait.
        let e = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
            match sched.wait(-1, 256, 40) {{
                Result.Ok(events) => print_i64(50 + events),
                Result.Err(code) => print_i64(-code),
            }}
            5
        }}));
        let mut turns = 0;
        while turns < 3 {{
            let _ = sched.yield_now();
            turns = turns + 1;
        }}
        print_i64(0);
        sched.cancel(d);
        sched.cancel(e);
        done(sched.join(a)) + done(sched.join(b)) + done(sched.join(c))
            + done(sched.join(d)) + done(sched.join(e))
    }}));
    print_i64(root);
}}"
        ),
        "0\n-125\n2\n50\n3\n1\n4\n",
    );
}

/// STD-SYS-EPOLL: tasks wait on a socket, two of them on the same one
/// (each on its own copy); a wait for data times out until the peer closes,
/// and the socket is writable at once.
#[test]
fn tasks_wait_on_a_socket() {
    agree(
        &format!(
            "{PRELUDE}
use std.net;
use std.net.Conn;

fn conn(result: Result<Conn, i64>) -> Conn ! {{io}} {{
    match result {{
        Result.Ok(conn) => conn,
        Result.Err(code) => {{ print_i64(-code); panic() }},
    }}
}}

fn readable(fd: i64) -> i64 ! {{io, Sched}} {{
    match sched.wait(fd, 1, 5000) {{
        Result.Ok(events) => events & 1,
        Result.Err(code) => -code,
    }}
}}

fn main() -> Unit ! {{io, alloc, suspend}} {{
    let host = Bytes.from(\"127.0.0.1\");
    let listener = match net.listen(&host, 0, 4, false) {{
        Result.Ok(listener) => listener,
        Result.Err(code) => {{ print_i64(-code); panic() }},
    }};
    let port = match net.local_port(&listener) {{ Result.Ok(port) => port, Result.Err(_) => 0 }};
    // Outside a task scope the waits of std.net are plain polls.
    let client = conn(net.connect(&host, port, 1000));
    let server = conn(net.accept(&listener, 1000));
    let fd = net.descriptor(&server);
    let root = sched.run(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{
        let a = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ readable(fd) }}));
        let b = sched.spawn(Fiber.new::<Sched>(fn() -> i64 ! {{Sched, io, alloc}} {{ readable(fd) }}));
        // Nothing to read yet.
        match sched.wait(fd, 1, 30) {{
            Result.Ok(events) => print_i64(events),
            Result.Err(code) => print_i64(-code),
        }}
        match sched.wait(fd, 4, 1000) {{
            Result.Ok(events) => print_i64(events & 4),
            Result.Err(code) => print_i64(-code),
        }}
        // The peer closes: both readers wake.
        let _ = net.close(client);
        done(sched.join(a)) * 10 + done(sched.join(b))
    }}));
    print_i64(root);
    let _ = net.close(server);
    let _ = net.close_listener(listener);
}}"
        ),
        "0\n4\n11\n",
    );
}

/// Build `source` with `flags` (and `--stats`), with the built-in tasks on
/// std.sched's `task_loop` when `kush_scheduler`; its output and allocation
/// count.
fn built_tasks(source: &str, flags: &[&str], kush_scheduler: bool) -> (String, usize) {
    let scratch = kush::native::Scratch::new(&std::env::temp_dir()).unwrap();
    let root = scratch.path();
    fs::write(root.join("main.kush"), source).unwrap();
    let mut build = Command::new(env!("CARGO_BIN_EXE_kush"));
    build
        .current_dir(root)
        .args(["build", "main.kush", "-o", "program", "--stats"])
        .args(flags)
        .env_remove("KUSH_BACKEND");
    // The default since TASKS-SWITCH step 3; `c` keeps the C scheduler.
    if kush_scheduler {
        build.env_remove("KUSH_TASK_SCHEDULER");
    } else {
        build.env("KUSH_TASK_SCHEDULER", "c");
    }
    let built = build.output().unwrap();
    assert!(
        built.status.success(),
        "{flags:?}: {}\n{source}",
        String::from_utf8_lossy(&built.stderr)
    );
    let output = Command::new(root.join("program")).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{flags:?}: {stderr}\n{source}");
    let stats = stderr
        .lines()
        .find(|line| line.starts_with("allocation-stats: "))
        .unwrap();
    let count = |name: &str| {
        stats
            .split_whitespace()
            .find_map(|part| part.strip_prefix(name)?.strip_prefix('='))
            .and_then(|value| value.parse::<usize>().ok())
            .unwrap()
    };
    assert_eq!(count("allocations"), count("deallocations"), "{stats}");
    (
        String::from_utf8_lossy(&output.stdout).into_owned(),
        count("allocations"),
    )
}

/// TASKS-SWITCH: the built-in `Task.*` forms on std.sched's `task_loop`
/// (the default) print what they print on the C scheduler, on both
/// backends; the loop's own vectors show that it ran.
#[test]
fn builtin_tasks_run_on_the_kush_scheduler() {
    let programs = [
        (
            "use std.task.TaskExit;
fn worker(n: i64) -> i64 ! {io, suspend} {
    print_i64(n * 10 + 1);
    Task.yield();
    print_i64(n * 10 + 2);
    n
}
fn main() -> Unit ! {io, alloc, suspend} {
    Task.scope(fn() -> Unit ! {io, alloc, suspend} {
        let a: Task<i64> = Task.spawn(fn() -> i64 ! {io, suspend} { worker(1) });
        let b: Task<i64> = Task.spawn(fn() -> i64 ! {io, suspend} { worker(2) });
        print_i64(0);
        match Task.join(a) {
            TaskExit.Completed(v) => print_i64(v),
            TaskExit.Cancelled => print_i64(-1),
        }
        match Task.join(b) {
            TaskExit.Completed(v) => print_i64(v),
            TaskExit.Cancelled => print_i64(-2),
        }
    })
}",
            "0\n11\n21\n12\n22\n1\n2\n",
        ),
        (
            "use std.result.Result;
use std.task.TaskExit;
use std.time;
fn sleeper(milliseconds: i64, mark: i64) -> i64 ! {io, suspend} {
    match time.wait_ms(milliseconds) {
        Result.Ok(_) => mark,
        Result.Err(code) => -code,
    }
}
fn show(exit: TaskExit<i64>) -> Unit ! {io} {
    match exit {
        TaskExit.Completed(value) => print_i64(value),
        TaskExit.Cancelled => print_i64(-1),
    }
}
fn main() -> Unit ! {io, alloc, suspend} {
    Task.scope(fn() -> Unit ! {io, alloc, suspend} {
        let slow = Task.spawn(fn() -> i64 ! {io, suspend} { sleeper(60, 3) });
        let fast = Task.spawn(fn() -> i64 ! {io, suspend} { sleeper(20, 1) });
        let forever = Task.spawn(fn() -> i64 ! {io, suspend} { sleeper(60000, 9) });
        let middle = Task.spawn(fn() -> i64 ! {io, suspend} { sleeper(40, 2) });
        let _ = Task.yield();
        Task.cancel(&forever);
        show(Task.join(fast));
        show(Task.join(middle));
        show(Task.join(slow));
        show(Task.join(forever));
    });
}",
            "1\n2\n3\n-1\n",
        ),
    ];
    for (source, expected) in programs {
        for flags in native_builds() {
            let (c_output, c_allocations) = built_tasks(source, &flags, false);
            assert_eq!(c_output, expected, "C scheduler {flags:?}\n{source}");
            let (output, allocations) = built_tasks(source, &flags, true);
            assert_eq!(output, expected, "std.sched {flags:?}\n{source}");
            assert!(
                allocations > c_allocations,
                "{flags:?}: task_loop did not run ({allocations} <= {c_allocations})"
            );
        }
    }
}
