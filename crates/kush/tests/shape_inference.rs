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
"#;

fn agrees(body: &str, expected: i64) {
    let source = format!("{OPT}\nfn main() -> i64 ! {{}} {{ {body} }}");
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
    let source = format!("{OPT}\nfn main() -> i64 ! {{}} {{ {body} }}");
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
