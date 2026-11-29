//! FND-INFER-SHAPES: literals, locals and generic constructors fix a generic
//! call's type parameters even when they come after the argument that needs
//! them (docs/bidirectional-inference.md section 2).
//!
//! Accepted programs run in the reference evaluator and natively; programs
//! the pre-pass does not settle keep today's diagnostics.

use kush::executable::check;

const OPT: &str = r#"
enum Opt<T> { Some(T), None }
fn first<T>(o: Opt<T>, d: T) -> T ! {} { match o { Opt.Some(x) => x, Opt.None => d } }
fn both<T>(a: T, b: T) -> T ! {} { a }
fn over<T>(o: Opt<T>, f: fn(T) -> T ! {}) -> i64 ! {} { 1 }
fn apply<T>(o: Opt<T>, f: fn(T) -> T ! {}, x: T) -> T ! {} { f(x) }
fn make<T>(f: fn() -> T ! {}, o: Opt<T>) -> T ! {} { first(o, f()) }
"#;

fn agrees(body: &str, expected: i64) {
    let source = format!("{OPT}\nfn main() -> i64 ! {{alloc}} {{ {body} }}");
    let program = check(&source).unwrap_or_else(|error| panic!("{error:?}\n{source}"));
    assert_eq!(
        program.evaluate(&mut Vec::new()).unwrap(),
        expected,
        "{source}"
    );
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let scratch = kush::native::Scratch::new(&std::env::temp_dir()).unwrap();
        let binary = scratch.path().join("shape-inference");
        kush::native::build(&program, &binary).unwrap();
        let native = std::process::Command::new(&binary).output().unwrap();
        assert_eq!(
            native.status.code(),
            Some((expected as u64 & 255) as i32),
            "{source}"
        );
    }
}

fn rejects(body: &str, fragment: &str) {
    let source = format!("{OPT}\nfn main() -> i64 ! {{alloc}} {{ {body} }}");
    let error = check(&source).unwrap_err();
    assert!(
        error.message.contains(fragment),
        "expected {fragment:?}, got {:?}\n{source}",
        error.message
    );
}

#[test]
fn a_later_literal_fixes_an_earlier_constructor() {
    agrees("first(Opt.None, 3)", 3);
}

#[test]
fn a_later_local_fixes_an_earlier_literal() {
    agrees("let b: u8 = 4; let y = both(3, b); Int.convert(y)", 3);
}

#[test]
fn a_constructor_payload_and_a_local_agree() {
    agrees(
        "let b: u8 = 9; let z = first(Opt.Some(5), b); Int.convert(z)",
        5,
    );
}

#[test]
fn a_local_constructor_value_fixes_the_literal() {
    agrees(
        "let o: Opt<u8> = Opt.None; let w = first(o, 7); Int.convert(w)",
        7,
    );
}

#[test]
fn tuples_of_literals_are_shaped() {
    agrees("let p = both((1, true), (2, false)); p.0", 1);
}

#[test]
fn a_lone_literal_still_defaults_to_i64() {
    agrees(
        "let x = both(1, 2); x + 9223372036854775000",
        9223372036854775001,
    );
}

#[test]
fn disagreeing_arguments_keep_todays_diagnostic() {
    rejects("let b: u8 = 4; both(b, true); 0", "type mismatch");
}

#[test]
fn an_unshaped_argument_leaves_the_constructor_unsolved() {
    // The block is checked normally, so `Opt.None` still has no expected type.
    rejects(
        "let r = first(Opt.None, { 3 }); r",
        "generic constructor needs an expected enum type",
    );
}

/// FND-INFER-BUILTINS: `Vec.push`'s receiver takes its element type from the
/// expected result and the pushed value.
#[test]
fn an_empty_push_receiver_takes_the_expected_element() {
    agrees(
        "let v: Vec<i64> = Vec.push(Vec.new(), 7); Vec.get(&v, 0)",
        7,
    );
}

#[test]
fn an_empty_push_receiver_takes_the_value_type() {
    agrees(
        "let b: u8 = 3; let w = Vec.push(Vec.with_capacity(4), b); \
         Int.convert(Vec.get(&w, 0))",
        3,
    );
}

#[test]
fn builtin_calls_are_shaped_inside_generic_calls() {
    agrees(
        "let b: u8 = 6; let x = Vec.push(Vec.new(), 5); \
         let y = both(Vec.push(Vec.new(), 1), x); \
         let z = both(Box.new(2), Box.new(b)); \
         Vec.len(&y) + Int.convert(Box.take(z))",
        3,
    );
}

#[test]
fn an_unsolved_element_keeps_todays_diagnostic() {
    rejects(
        "let v = Vec.push(Vec.new(), Vec.new()); 0",
        "cannot infer the element type",
    );
}

/// FND-INFER-LAMBDAS: a lambda argument's written types fix type arguments
/// an earlier argument needs.
#[test]
fn an_annotated_lambda_fixes_an_earlier_constructor() {
    agrees("let r = over(Opt.None, fn(x: i64) -> i64 ! {} { x }); r", 1);
}

#[test]
fn a_lambda_result_type_fixes_a_later_constructor() {
    agrees("let r = make(fn() -> i64 ! {} { 4 }, Opt.None); r", 4);
}

#[test]
fn an_unannotated_lambda_takes_the_literal_type() {
    // The lambda's omitted types are variables: the literal fixes T, and the
    // constructor before it gets Opt<u8>.
    agrees(
        "let b: u8 = 2; let r = apply(Opt.None, fn(x) { x + 1 }, b); Int.convert(r)",
        3,
    );
}

/// FND-INFER-LET: an unannotated `let` takes what its value leaves open
/// from the binding's first use.
#[test]
fn a_let_takes_its_element_type_from_the_first_push() {
    agrees("let mut v = Vec.new(); v = Vec.push(v, 3); Vec.len(&v)", 1);
    agrees(
        "let mut v = Vec.new(); Vec.push(&mut v, 4); Vec.get(&v, 0)",
        4,
    );
    agrees("let mut v = Vec.new(); v = v.push(5); Vec.get(&v, 0)", 5);
}

#[test]
fn a_let_takes_its_type_from_a_generic_argument() {
    let source = format!(
        "{OPT}\nfn keep<T>(v: Vec<T>, x: T) -> Vec<T> ! {{alloc}} {{ Vec.push(v, x) }}\n\
         fn main() -> i64 ! {{alloc}} {{ let b: u8 = 9; let v = Vec.new(); let w = keep(v, b); \
         Int.convert(Vec.get(&w, 0)) }}"
    );
    let program = check(&source).unwrap_or_else(|error| panic!("{error:?}"));
    assert_eq!(program.evaluate(&mut Vec::new()).unwrap(), 9);
}

#[test]
fn a_let_first_use_takes_earlier_locals() {
    agrees(
        "let b: u8 = 7; let mut v = Vec.new(); v = Vec.push(v, b); Int.convert(Vec.get(&v, 0))",
        7,
    );
}

#[test]
fn a_let_whose_first_use_does_not_fix_it_keeps_the_diagnostic() {
    rejects(
        "let v = Vec.new(); let n = Vec.len(&v); 0",
        "cannot infer the element type",
    );
}

#[test]
fn a_lambda_alone_still_needs_an_annotation_somewhere() {
    rejects(
        "let r = over(Opt.None, fn(x) { x }); 0",
        "generic constructor needs an expected enum type",
    );
}
