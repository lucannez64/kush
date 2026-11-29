//! FND-MIR: the control-flow-graph IR (docs/mir-design.md).
//!
//! Every body the builder produces for the example corpus passes the
//! verifier and reads back from its text form; native code, always lowered
//! from it (FND-MIR-DEFAULT), behaves as the reference evaluator does.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use kush::{
    executable,
    native::{self, CodegenOptions, LinkSpec, Scratch},
};
use std::{fs, path::Path, process::Command};

fn examples() -> Vec<std::path::PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut files = fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "kush"))
        .collect::<Vec<_>>();
    files.sort();
    files
}

#[test]
fn every_built_body_verifies_and_reads_back_from_its_text() {
    let (mut built, mut total, mut checked) = (0, 0, 0);
    for path in examples() {
        let Ok(program) = kush::program::load_path(&path) else {
            continue;
        };
        let Ok(program) = executable::check_program(&program) else {
            continue;
        };
        let (covered, functions) = kush::mir::coverage(&program);
        built += covered;
        total += functions;
        checked +=
            kush::mir::self_check(&program).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    }
    assert_eq!(checked, built);
    // The corpus exercises the builder; coverage only grows.
    assert!(
        built >= 300,
        "MIR covers {built} of {total} example functions"
    );
}

#[test]
fn the_text_form_is_stable() {
    let program = executable::check(
        "fn count(limit: i64) -> i64 {
            let mut i = 0;
            while i < limit { i = i + 1; }
            i
        }
        fn main() -> Unit ! {io} { print_i64(count(3)); }",
    )
    .unwrap();
    let text = kush::mir::dump(&program);
    let count = text
        .split("\n\n")
        .find(|part| part.contains("fn \"count\""))
        .unwrap();
    assert_eq!(
        count,
        "// function 1
fn \"count\"(_0: i64) -> i64 {
    let mut _1: i64;
    temp _2: bool;
    temp _3: i64;
    bb0: {
        _1 = const 0: i64 @54..55;
        goto bb1 @69..99;
    }
    bb1: {
        _2 = Lt(copy _1, copy _0) @75..84;
        switch move _2 [0 -> bb3] otherwise bb2 @69..99;
    }
    bb2: {
        _1 = int unchecked_add i64 i64(copy _1, const 1: i64) @91..96;
        goto bb1 @69..99;
    }
    bb3: {
        return copy _1 @112..113;
    }
}
"
    );
}

/// Build `source` natively (from the MIR) and run it; it must print what
/// the reference evaluator prints, and panic where the evaluator fails.
fn agrees_with_the_evaluator(source: &str) -> String {
    program_agrees_with_the_evaluator(&executable::check(source).unwrap(), false)
}

/// As [`agrees_with_the_evaluator`], from `base` options instead of the
/// default ones.
fn agrees_with_the_evaluator_in(source: &str, base: CodegenOptions) -> String {
    compare_with_the_evaluator(&executable::check(source).unwrap(), false, base)
}

/// As [`agrees_with_the_evaluator`]; with `stats`, the program also reports
/// its allocations, which must all be released.
fn program_agrees_with_the_evaluator(program: &executable::Executable, stats: bool) -> String {
    compare_with_the_evaluator(program, stats, CodegenOptions::default())
}

fn compare_with_the_evaluator(
    program: &executable::Executable,
    stats: bool,
    codegen: CodegenOptions,
) -> String {
    let mut reference = Vec::new();
    let evaluated = program.evaluate(&mut reference);
    let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
    let binary = scratch.path().join("program");
    native::build_with_codegen(program, &binary, stats, &LinkSpec::default(), codegen).unwrap();
    let output = Command::new(&binary).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&reference),
        "{evaluated:?}"
    );
    match evaluated {
        Ok(value) => assert_eq!(output.status.code(), Some(i32::from(value as u8))),
        Err(error) => assert!(!output.status.success(), "{error:?}"),
    }
    if stats {
        let report = String::from_utf8_lossy(&output.stderr).into_owned();
        let count = |key: &str| {
            report
                .split_whitespace()
                .find_map(|word| word.strip_prefix(key))
                .and_then(|value| value.parse::<u64>().ok())
                .unwrap_or_else(|| panic!("no {key} in {report}"))
        };
        assert_eq!(count("allocations="), count("deallocations="), "{report}");
    }
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn scalar_control_flow_matches_the_evaluator() {
    let output = agrees_with_the_evaluator(
        "fn fib(n: i64) -> i64 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }
        fn classify(x: i64) -> i64 {
            match x { 0 => 10, 1 | 2 => 20, n if n > 100 => n, _ => 30 }
        }
        fn first_square_over(limit: i64) -> i64 {
            let mut i = 0;
            loop {
                i = i + 1;
                if i * i <= limit { continue; }
                break i;
            }
        }
        fn narrow(x: u8) -> u8 { (x ^ 15) & 255 }
        fn main() -> Unit ! {io} {
            let mut i = 0;
            let mut total = 0;
            while i < 15 { total = total + fib(i); i = i + 1; }
            print_i64(total);
            print_i64(classify(0) + classify(2) + classify(500) + classify(7));
            print_i64(first_square_over(50));
            print_i64(if total > 10 && i == 15 || false { 1 } else { 0 });
            print_i64(if narrow(200) == 199 { 1 } else { 0 });
            let mut x = 0;
            print_i64({ x = 1; x } + { x = 2; x } * 10);
        }",
    );
    assert_eq!(output, "986\n560\n8\n1\n1\n21\n");
}

#[test]
fn records_and_enums_match_the_evaluator() {
    let source = "
        struct Point { x: i64, y: i64 }
        struct Segment { from: Point, to: Point }
        enum Shape { Dot(Point), Line(Segment), Empty }
        enum Sign { Negative, Zero, Positive }
        enum Maybe { Just(i64), Nothing }
        fn sign(x: i64) -> Sign {
            if x < 0 { Sign.Negative } else if x == 0 { Sign.Zero } else { Sign.Positive }
        }
        fn shift(p: Point, by: i64) -> Point { Point { x: p.x + by, y: p.y - by } }
        fn length(s: Segment) -> i64 { (s.to.x - s.from.x) + (s.to.y - s.from.y) }
        fn weight(shape: Shape) -> i64 {
            match shape {
                Shape.Dot(Point { x: 0, y }) => y,
                Shape.Dot(p) => p.x * 10 + p.y,
                Shape.Line(s) if length(s) > 100 => 100,
                Shape.Line(s) => length(s),
                Shape.Empty => -1,
            }
        }
        fn code(s: Sign) -> i64 {
            match s { Sign.Negative | Sign.Zero => 0, Sign.Positive => 1 }
        }
        fn first(o: Maybe, fallback: i64) -> i64 {
            match o { Maybe.Just(v) => v, Maybe.Nothing => fallback }
        }
        fn main() -> Unit ! {io} {
            let p = shift(Point { x: 1, y: 2 }, 3);
            print_i64(p.x * 100 + p.y);
            let s = Segment { from: p, to: shift(p, 5) };
            print_i64(length(s));
            print_i64(weight(Shape.Dot(Point { x: 0, y: 7 })));
            print_i64(weight(Shape.Dot(p)));
            print_i64(weight(Shape.Line(s)));
            print_i64(weight(Shape.Line(Segment { from: p, to: Point { x: 500, y: 500 } })));
            print_i64(weight(Shape.Empty));
            print_i64(code(sign(-3)) + code(sign(0)) * 10 + code(sign(9)) * 100);
            print_i64(first(Maybe.Just(4), 0) + first(Maybe.Nothing, 30));
        }";
    let program = executable::check(source).unwrap();
    let (built, total) = kush::mir::coverage(&program);
    assert!(
        built + 1 >= total,
        "MIR covers {built} of {total} functions"
    );
    let output = agrees_with_the_evaluator(source);
    assert_eq!(output, "399\n0\n7\n39\n0\n100\n-1\n100\n34\n");
}

#[test]
fn owned_values_are_dropped_once_on_return_break_and_unwind() {
    let source = "
        use std.result.Result;
        use std.task.Panic;
        struct Pair { left: Box<i64>, right: i64 }
        enum Tree { Leaf(i64), Node(Box<i64>, Box<i64>) }
        fn keep(p: Pair) -> i64 { p.right }
        fn open(b: Box<i64>) -> i64 { b.take() }
        fn sum(t: Tree) -> i64 {
            match t { Tree.Leaf(v) => v, Tree.Node(a, _) => open(a) }
        }
        fn hold(depth: i64, fail: Bool) -> i64 ! {alloc} {
            let a = Box.new(depth);
            let p = Pair { left: Box.new(1), right: depth };
            if depth == 0 {
                if fail { panic(); }
                return 0;
            }
            hold(depth - 1, fail) + keep(p) + a.take()
        }
        fn first_large(limit: i64) -> i64 ! {alloc} {
            let mut i = 0;
            loop {
                let b = Box.new(i * i);
                i = i + 1;
                if i == 2 { continue; }
                if open(b) > limit { break i; }
            }
        }
        fn show(result: Result<i64, Panic>) -> Unit ! {io} {
            match result { Result.Ok(value) => print_i64(value), Result.Err(_) => print_i64(-1) }
        }
        fn main() -> Unit ! {io, alloc, suspend} {
            print_i64(sum(Tree.Node(Box.new(7), Box.new(8))) + sum(Tree.Leaf(3)));
            print_i64(first_large(10));
            show(Task.catch(fn() -> i64 ! {alloc} { hold(3, false) }));
            show(Task.catch(fn() -> i64 ! {alloc} { hold(3, true) }));
        }";
    let program = kush::program::load_source("<mir-owned>", source).unwrap();
    let program = executable::check_program(&program).unwrap();
    let covered = ["keep", "open", "sum", "hold", "first_large"];
    let text = kush::mir::dump(&program);
    for name in covered {
        assert!(
            text.contains(&format!("fn \"{name}\"(")),
            "{name} is not covered\n{text}"
        );
    }
    let output = program_agrees_with_the_evaluator(&program, true);
    assert_eq!(output, "10\n5\n12\n-1\n");
}

#[test]
fn references_read_and_write_through_places() {
    let source = "
        struct Point { x: i64, y: i64 }
        struct Line { from: Point, to: Point }
        fn width(line: &Line) -> i64 { line.to.x - line.from.x }
        fn nudge(p: &mut Point, by: i64) -> Unit { p.x = p.x + by; }
        fn reset(p: &mut Point) -> Unit { *p = Point { x: 0, y: 0 }; }
        fn read(x: &i64) -> i64 { *x }
        fn bump(x: &mut i64) -> Unit { *x = *x + 1; }
        struct Holder { b: Box<i64>, n: i64 }
        fn swap_box(slot: &mut Holder, value: i64) -> Unit ! {alloc} {
            *slot = Holder { b: Box.new(value), n: value };
        }
        fn main() -> Unit ! {io, alloc} {
            let mut line = Line { from: Point { x: 1, y: 2 }, to: Point { x: 9, y: 4 } };
            print_i64(width(&line));
            nudge(&mut line.to, 5);
            print_i64(width(&line));
            let mut p = Point { x: 3, y: 4 };
            nudge(&mut p, 10);
            print_i64(p.x);
            reset(&mut p);
            print_i64(p.x + p.y);
            let mut n = 41;
            bump(&mut n);
            print_i64(read(&n));
            let mut h = Holder { b: Box.new(1), n: 1 };
            swap_box(&mut h, 7);
            print_i64(h.n);
        }";
    let program = kush::program::load_source("<mir-refs>", source).unwrap();
    let program = executable::check_program(&program).unwrap();
    let text = kush::mir::dump(&program);
    for name in [
        "width", "nudge", "reset", "read", "bump", "swap_box", "main",
    ] {
        assert!(
            text.contains(&format!("fn \"{name}\"(")),
            "{name} is not covered\n{text}"
        );
    }
    let output = program_agrees_with_the_evaluator(&program, true);
    assert_eq!(output, "8\n13\n13\n0\n42\n7\n");
}

#[test]
fn builtins_views_and_arrays_match_the_evaluator() {
    let source = "
        fn total(values: &[i64]) -> i64 {
            let mut sum = 0;
            let mut i = 0;
            while i < values.len() { sum = sum + values[i]; i = i + 1; }
            sum
        }
        fn middle(values: &[i64]) -> i64 { total(&values[1..values.len() - 1]) }
        fn letters(text: &str) -> i64 { text.len() * 100 + text.scalar_len() }
        fn main() -> Unit ! {io, alloc} {
            let array: [i64; 5] = [1, 2, 3, 4, 5];
            print_i64(total(&array[..]));
            print_i64(middle(&array[..]));
            let mut list: Vec<i64> = Vec.with_capacity(2);
            list.push(10);
            list.push(20);
            list.push(30);
            print_i64(total(&list[..]));
            print_i64(middle(&list[..]));
            let text = \"héllo\";
            let view: &str = text.as_str();
            print_i64(letters(view));
            print_i64(letters(&view[3..6]));
            let mut bytes = Bytes.with_capacity(1);
            bytes.push(7);
            print_i64(bytes.len() + bytes.get(0));
        }";
    let program = executable::check(source).unwrap();
    let (built, total) = kush::mir::coverage(&program);
    assert_eq!(built, total, "{}", kush::mir::dump(&program));
    let output = program_agrees_with_the_evaluator(&program, true);
    assert_eq!(output, "15\n9\n60\n20\n605\n303\n8\n");
}

#[test]
fn closures_and_indirect_calls_match_the_evaluator() {
    let source = "
        struct Pair { left: i64, right: i64 }
        fn apply(f: fn(i64) -> i64 ! {}, x: i64) -> i64 { f(x) }
        fn twice(f: fn(i64) -> i64 ! {}, x: i64) -> i64 { f(f(x)) }
        fn apply_once(f: once fn(i64) -> i64 ! {}, x: i64) -> i64 { f(x) }
        fn split(f: once fn(i64) -> Pair ! {}, x: i64) -> i64 { let p = f(x); p.left * 10 + p.right }
        fn run_once(f: once fn() -> i64 ! {alloc}) -> i64 ! {alloc} { f() }
        fn inc(x: i64) -> i64 { x + 1 }
        fn main() -> Unit ! {io, alloc} {
            print_i64(apply(inc, 4));
            print_i64(twice(fn(x: i64) -> i64 ! {} { x * 3 }, 2));
            let offset = 10;
            print_i64(apply_once(fn(x: i64) -> i64 ! {} { x + offset }, 5));
            print_i64(split(fn(x: i64) -> Pair ! {} { Pair { left: x, right: x + offset } }, 2));
            let boxed = Box.new(7);
            print_i64(run_once(fn() -> i64 ! {alloc} { boxed.take() + 1 }));
            let mut values: [i64; 2] = [1, 2];
            let view: &mut [i64] = &mut values[..];
            let bump = fn(by: i64) -> Unit ! {} { Slice.set(view, 0, Slice.get(view, 0) + by); };
            bump(5);
            print_i64(values[0]);
        }";
    let program = kush::program::load_source("<mir-closures>", source).unwrap();
    let program = executable::check_program(&program).unwrap();
    let (built, total) = kush::mir::coverage(&program);
    assert_eq!(built, total, "{}", kush::mir::dump(&program));
    let output = program_agrees_with_the_evaluator(&program, true);
    assert_eq!(output, "5\n18\n15\n32\n8\n6\n");
}

/// Every example program the MIR covers completely (and that reads no
/// input) behaves the same on both paths: output, exit status and balanced
/// allocations.
#[test]
fn fully_covered_examples_match_the_evaluator() {
    let mut compared = Vec::new();
    for path in examples() {
        let source = fs::read_to_string(&path).unwrap();
        if source.contains("stdin") {
            continue;
        }
        let Ok(program) = kush::program::load_path(&path) else {
            continue;
        };
        let Ok(program) = executable::check_program(&program) else {
            continue;
        };
        let (built, total) = kush::mir::coverage(&program);
        if built != total || total == 0 || !source.contains("fn main(") {
            continue;
        }
        program_agrees_with_the_evaluator(&program, true);
        compared.push(path.file_stem().unwrap().to_string_lossy().into_owned());
    }
    // Coverage only grows: these must stay compared.
    for name in [
        "functions",
        "subtyping",
        "traits",
        "results",
        "ownership",
        "slices",
    ] {
        assert!(
            compared.iter().any(|c| c == name),
            "{name} not compared: {compared:?}"
        );
    }
    assert!(compared.len() >= 30, "{compared:?}");
}

#[test]
fn alternatives_bind_and_drop_as_in_the_evaluator() {
    let source = "
        enum Shape { Square(i64), Wide(i64, i64), Dot }
        enum Held { One(Box<i64>, i64), Two(i64, Box<i64>), Empty }
        fn side(s: Shape) -> i64 {
            match s { Shape.Square(n) | Shape.Wide(n, _) => n, Shape.Dot => 0 }
        }
        fn count(h: Held) -> i64 {
            match h { Held.One(_, n) | Held.Two(n, _) => n, Held.Empty => -1 }
        }
        fn main() -> Unit ! {io, alloc} {
            print_i64(side(Shape.Square(3)) + side(Shape.Wide(4, 9)) + side(Shape.Dot));
            print_i64(count(Held.One(Box.new(1), 10)) + count(Held.Two(20, Box.new(2))));
            print_i64(count(Held.Empty));
        }";
    let program = executable::check(source).unwrap();
    let (built, total) = kush::mir::coverage(&program);
    assert_eq!(built, total, "{}", kush::mir::dump(&program));
    let output = program_agrees_with_the_evaluator(&program, true);
    assert_eq!(output, "7\n30\n-1\n");
}

/// FND-MIR-DROP-FLAGS: a drop-flag test whose outcome is known is folded.
/// On normal paths only a value moved on some paths (`pick` moves `a` or
/// `b`) keeps a test; the shared unwind cleanup (blocks without an
/// `(unwind ..)` of their own) is reached from many points and keeps its.
#[test]
fn drop_flags_are_tested_only_where_paths_disagree() {
    let program = executable::check(
        "struct Pair { left: Box<i64>, right: i64 }
        fn keep(p: Pair) -> i64 { p.right }
        fn open(b: Box<i64>) -> i64 { b.take() }
        fn pick(flag: Bool) -> i64 ! {alloc} {
            let a = Box.new(1);
            let b = Box.new(2);
            if flag { open(a) } else { open(b) }
        }
        fn main() -> Unit ! {io, alloc} {
            print_i64(keep(Pair { left: Box.new(5), right: 6 }) + pick(true) + pick(false));
        }",
    )
    .unwrap();
    let text = kush::mir::dump(&program);
    let mut conditional = 0;
    for function in text.split("\n\n") {
        let pick = function.contains("fn \"pick\"(");
        let flags = function
            .lines()
            .filter_map(|line| line.trim().strip_prefix("temp "))
            .filter_map(|decl| decl.strip_suffix(": bool;"))
            .map(|local| local.trim_start_matches("mut ").to_string())
            .collect::<Vec<_>>();
        let mut in_cleanup = false;
        for line in function.lines() {
            let line = line.trim();
            if line.starts_with("bb") && line.ends_with('{') {
                in_cleanup = !line.contains("(unwind");
            }
            if let Some(rest) = line.strip_prefix("switch copy ") {
                let tested = rest.split_whitespace().next().unwrap();
                if !in_cleanup && flags.iter().any(|flag| flag == tested) {
                    assert!(pick, "a flag test on a normal path: {line}\n{function}");
                    conditional += 1;
                }
            }
        }
    }
    assert!(conditional > 0, "the moves in `pick` need a dynamic flag");
    let output = program_agrees_with_the_evaluator(&program, true);
    assert_eq!(output, "9\n");
}

#[test]
fn checked_arithmetic_panics_as_in_the_evaluator() {
    agrees_with_the_evaluator(
        "fn grow(x: i64) -> i64 { x * 1000000000000 }
        fn main() -> Unit ! {io} { print_i64(1); print_i64(grow(grow(3))); }",
    );
    agrees_with_the_evaluator(
        "fn half(x: i64, y: i64) -> i64 { x / y }
        fn main() -> Unit ! {io} { print_i64(half(4, 2)); print_i64(half(1, 0)); }",
    );
}

#[test]
fn proved_upper_bounds_keep_the_sign_check() {
    // FND-MIR-BOUNDS: under `i < xs.len()` a release build drops the upper
    // bound check of `xs[i]`, but a negative index must still panic.
    let output = agrees_with_the_evaluator_in(
        "fn sum(xs: &[i64], start: i64) -> i64 {
            let mut i = start;
            let mut total = 0;
            while i < xs.len() { total = total + xs[i]; i = i + 1; }
            total
        }
        fn main() -> Unit ! {io, alloc} {
            let v = [1, 2, 3, 4];
            print_i64(sum(v[..], 0));
            print_i64(sum(v[..], 2));
            print_i64(sum(v[..], -1));
        }",
        CodegenOptions::release(),
    );
    assert_eq!(output, "10\n7\n");
}

#[test]
fn versioned_slice_loops_compute_as_before() {
    // FND-MIR-SLICE-VERSION: release builds run loops over views in a copy
    // specialized to whole consecutive elements.
    let output = agrees_with_the_evaluator_in(
        "fn scale(xs: &mut [i64], k: i64) -> Unit {
            let mut i = 0;
            while i < xs.len() { xs[i] = xs[i] * k; i = i + 1; }
        }
        fn sum(xs: &[i64]) -> i64 {
            let mut i = 0;
            let mut total = 0;
            while i < xs.len() { total = total + xs[i]; i = i + 1; }
            total
        }
        fn main() -> Unit ! {io, alloc} {
            let mut v = [1, 2, 3, 4, 5];
            scale(&mut v[1..4], 10);
            print_i64(sum(v[..]));
            print_i64(sum(v[2..]));
        }",
        CodegenOptions::release(),
    );
    assert_eq!(output, "96\n75\n");
}

#[test]
fn shadowed_push_loops_compute_as_before() {
    // FND-MIR-PUSH-SHADOWS: LLVM release builds keep a pushed vector's
    // length and capacity in locals across the loop. Deferred overflow
    // checks stay off, so the loops take the MIR path.
    let clang = std::env::var("KUSH_CLANG").unwrap_or_else(|_| "clang".into());
    if Command::new(clang).arg("--version").output().is_err() {
        return;
    }
    let output = agrees_with_the_evaluator_in(
        "fn fill(n: i64) -> Vec<i64> ! {alloc} {
            let mut v: Vec<i64> = Vec.with_capacity(0);
            let mut i = 0;
            while i < n {
                v = Vec.push(v, i * 3);
                if Vec.len(&v) % 7 == 0 { let first = Vec.get(&v, 0); v = Vec.push(v, first); }
                i = i + 1;
            }
            v
        }
        fn main() -> Unit ! {io, alloc} {
            let v = fill(5000);
            print_i64(Vec.len(&v));
            print_i64(Vec.get(&v, 4999));
        }",
        CodegenOptions {
            backend: native::Backend::Llvm,
            deferred_overflow: Some(false),
            ..CodegenOptions::release()
        },
    );
    assert_eq!(output.lines().count(), 2, "{output}");
}

#[test]
fn a_vector_passed_by_value_is_summed_and_dropped() {
    let output = agrees_with_the_evaluator(
        "fn total(values: Vec<i64>) -> i64 {
            let mut sum = 0;
            let mut i = 0;
            while i < values.len() { sum = sum + values.get(i); i = i + 1; }
            sum
        }
        fn square(x: i64) -> i64 { x * x }
        fn main() -> Unit ! {io, alloc} {
            let mut values: Vec<i64> = Vec.with_capacity(3);
            values.push(square(2));
            values.push(square(3));
            print_i64(total(values));
        }",
    );
    assert_eq!(output, "13\n");
}

#[test]
fn kush_mir_prints_the_ir_and_its_coverage() {
    let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
    let file = scratch.path().join("program.kush");
    fs::write(
        &file,
        "fn twice(x: i64) -> i64 { x + x }
        fn main() -> Unit ! {io} { print_i64(twice(4)); }",
    )
    .unwrap();
    let kush = env!("CARGO_BIN_EXE_kush");
    let output = Command::new(kush).arg("mir").arg(&file).output().unwrap();
    assert!(output.status.success());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("fn \"twice\"(_0: i64) -> i64 {"), "{text}");
    assert!(text.contains("call fn "), "{text}");
    let output = Command::new(kush)
        .args([Path::new("mir"), &file, Path::new("--stats")])
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "MIR covers 2 of 2 functions.\n"
    );
}

#[test]
fn kush_mir_with_build_flags_prints_the_ir_after_the_loop_passes() {
    let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
    let file = scratch.path().join("program.kush");
    fs::write(
        &file,
        "fn total(xs: &[i64]) -> i64 {
            let mut i = 0;
            let mut sum = 0;
            while i < xs.len() { sum = sum + xs[i]; i = i + 1; }
            sum
        }
        fn main() -> Unit ! {io} { print_i64(0); }",
    )
    .unwrap();
    let mir = |flags: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_kush"))
            .arg("mir")
            .arg(&file)
            .args(flags)
            .output()
            .unwrap();
        assert!(output.status.success(), "{flags:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    // As built: no pass has run.
    let built = mir(&[]);
    assert!(
        !built.contains(" below(") && !built.contains("deferred"),
        "{built}"
    );
    // A release build marks the guarded read and versions the loop.
    let release = mir(&["--release"]);
    assert!(release.contains(" below("), "{release}");
    assert!(release.contains("_0.2:i64 = const 8: i64"), "{release}");
    assert!(!release.contains("deferred"), "{release}");
    // An LLVM release build defers the loop's overflow checks.
    let llvm = mir(&["--release", "--backend", "llvm"]);
    for expected in ["deferred \"", "Certificate", " proved(", " below("] {
        assert!(llvm.contains(expected), "{expected}\n{llvm}");
    }
    let output = Command::new(env!("CARGO_BIN_EXE_kush"))
        .arg("mir")
        .arg(&file)
        .arg("--bogus")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
}

/// `KUSH_KEEP_PROVED_CHECKS=1` (benchmarks/proofs): the proofs still pass,
/// and every check they removed is back: proved arithmetic, shifts, slice
/// and byte reads become the checked operations. The result is the same.
#[test]
fn keep_proved_checks_restores_the_checks_proofs_removed() {
    let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
    let file = scratch.path().join("program.kush");
    fs::write(
        &file,
        "fn bump(x: u8) -> u8 ! {} { if x < 255 { x + 1 } else { x } }
        fn spread(x: u64) -> u64 ! {} { x << 3 }
        fn third(v: &[i64]) -> i64 ! {} { if Slice.len(v) > 2 { Slice.at(v, 2, _) } else { 0 } }
        fn first(b: &Bytes) -> i64 ! {} { if Bytes.len(b) > 0 { Bytes.at(b, 0, _) } else { 0 } }
        fn main() -> i64 ! {alloc} {
            let a: [i64; 3] = [1, 2, 40];
            let mut b = Bytes.with_capacity(1);
            b = Bytes.push(b, 7);
            let n: u8 = bump(2);
            let k: i64 = Int.convert(n);
            let s: u64 = spread(1);
            let m: i64 = Int.truncate(s);
            third(&a[..]) + first(&b) + k + m
        }",
    )
    .unwrap();
    let kush = |command: &str, keep: bool| {
        let mut process = Command::new(env!("CARGO_BIN_EXE_kush"));
        process.arg(command).arg(&file);
        if keep {
            process.env("KUSH_KEEP_PROVED_CHECKS", "1");
        } else {
            process.env_remove("KUSH_KEEP_PROVED_CHECKS");
        }
        process.output().unwrap()
    };
    let proved = String::from_utf8(kush("mir", false).stdout).unwrap();
    let kept = String::from_utf8(kush("mir", true).stdout).unwrap();
    let pairs = [
        (
            "unchecked_add u8 u8(copy _0, const 1: u8)",
            "Add(copy _0, const 1: u8)",
        ),
        (
            "unchecked_shl u64 u64(copy _0, const 3: i64)",
            "Shl(copy _0, const 3: i64)",
        ),
        (r#"[\"At\",\"I64\"]"#, r#"[\"Get\",\"I64\"]"#),
        ("byte_at(", r#"{\"Bytes\":\"Get\"}"#),
    ];
    for (unchecked, checked) in pairs {
        assert!(proved.contains(unchecked), "{unchecked}\n{proved}");
        assert!(!kept.contains(unchecked), "{unchecked}\n{kept}");
        assert!(kept.contains(checked), "{checked}\n{kept}");
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    for keep in [false, true] {
        assert_eq!(kush("run", keep).status.code(), Some(58), "keep: {keep}");
    }
}

/// FND-BORROWCK-MIR: the check MIR, built before suspension lowering.
fn check_text(source: &str) -> String {
    let program =
        kush::program::load_source("<input>", source).unwrap_or_else(|(_, e)| panic!("{e:?}"));
    let checked = executable::check_program_unlowered(&program).unwrap();
    kush::mir::check_dump(&checked)
}

fn check_lines(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| line.starts_with("// "))
        .collect()
}

#[test]
fn the_check_mir_records_loans_and_storage_ends() {
    let text = check_text(
        "struct P { a: i64, b: i64 }
        fn view(v: &[i64]) -> i64 ! {} { let s = &v[1..]; s.len() }
        fn main() -> i64 ! {alloc} {
            let mut p = P { a: 1, b: 2 };
            let r = &mut p.b;
            *r = 5;
            let mut v: Vec<i64> = Vec.new();
            v.push(1);
            let mut i = 0;
            while true {
                let w = &v;
                if i > 1 { break; }
                i = i + Vec.len(w);
            }
            view(&v[..]) + p.a
        }",
    );
    let lines = check_lines(&text);
    let has = |needle: &str| lines.iter().any(|line| line.contains(needle));
    // A view of a view borrows through it; a field reference borrows the
    // field's words, exclusively.
    assert!(has("loan bb0[0]: shared _0.*[const 1: i64..]"), "{text}");
    assert!(has(": exclusive _0.[1..2]"), "{text}");
    // `let w = &v` borrows the whole vector; `break` ends `w`'s storage, and
    // the function's end ends every local's.
    assert!(lines.iter().any(|l| l.ends_with(": shared _2")), "{text}");
    assert!(
        lines
            .iter()
            .filter(|line| line.starts_with("// storage dead"))
            .count()
            >= 3,
        "{text}"
    );
}

#[test]
fn the_check_mir_keeps_suspension_points() {
    let text = check_text(
        "effect Ask: i64 -> i64;
        fn main() -> i64 ! {alloc} {
            handle Ask: i64 -> i64 with fn(x: i64, resume: linear once fn(i64) -> i64 ! {}) -> i64 ! {} {
                resume(x + 1) + 0
            } {
                let a = 3;
                let b = perform Ask(a);
                a + b
            }
        }",
    );
    let suspend = check_lines(&text)
        .into_iter()
        .find(|line| line.starts_with("// suspend before"))
        .unwrap_or_else(|| panic!("{text}"));
    // The handled body's locals are the ones a loan must not keep across
    // the point.
    assert!(suspend.contains("body 0 locals [_"), "{suspend}");
    // The backend MIR of the same program has no such point: it is lowered.
    let lowered = kush::mir::dump(
        &executable::check(
            "effect Ask: i64 -> i64;
            fn main() -> i64 ! {alloc} {
                handle Ask: i64 -> i64 with fn(x: i64, resume: linear once fn(i64) -> i64 ! {}) -> i64 ! {} {
                    resume(x + 1) + 0
                } {
                    let a = 3;
                    let b = perform Ask(a);
                    a + b
                }
            }",
        )
        .unwrap(),
    );
    assert!(!lowered.contains("// suspend"), "{lowered}");
}

#[test]
fn a_match_arm_binding_ends_with_its_arm() {
    let text = check_text(
        "enum E { A(i64), B }
        fn f(e: E) -> i64 ! {} {
            match e { E.A(n) if n > 0 => n, E.A(m) => 0 - m, E.B => 0 }
        }
        fn main() -> i64 ! {} { f(E.A(3)) }",
    );
    let f = text
        .split("// function")
        .find(|part| part.contains("fn \"f\""))
        .unwrap_or_else(|| panic!("{text}"));
    let dead = check_lines(f)
        .into_iter()
        .filter(|line| line.starts_with("// storage dead"))
        .collect::<Vec<_>>();
    // `n` ends after its arm and where its guard fails; `m` after its arm.
    assert!(dead.len() >= 3, "{f}");
}

#[test]
fn a_staged_function_has_a_check_mir() {
    let text = check_text(
        "fn make() -> Code<fn(i64) -> i64 ! {}> ! {alloc} {
            quote fn(x: i64) -> i64 ! {} { x + 1 }
        }
        #[staged] fn inc(x: i64) -> i64 ! {} = make();
        fn main() -> i64 ! {} { inc(4) }",
    );
    assert!(text.contains("fn \"inc\""), "{text}");
    assert!(!text.contains("not lowered"), "{text}");
}
