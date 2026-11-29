//! PROOF-REFINE-KERNEL: every refinement obligation has a kernel statement
//! over the integers of `examples/integers.kush`, and the kernel checks that
//! it is a type (docs/proof-systems.md, option P-A stage 2b).
use kush::executable::check;
use kush::refinement_kernel::check_statements;

fn statement(source: &str) -> (usize, Vec<String>) {
    let program = check(source).unwrap();
    let certificates = program.certificates();
    let checked = check_statements(certificates).unwrap();
    let printed = certificates
        .iter()
        .map(|c| kush::exchange::term_sexp(&c.kernel_statement()).to_string())
        .collect();
    (checked, printed)
}

#[test]
fn a_linear_obligation_becomes_a_statement_over_integers() {
    let (checked, printed) = statement(
        r#"
        fn take(x: i64, erased p: { 2 * x <= 0 }) -> i64 ! {} { x }
        fn forward(x: i64, erased p: { 2 * x <= 1 }) -> i64 ! {} { take(x, _) }
        fn main() -> i64 ! {} { forward(0, _) }
    "#,
    );
    assert!(checked >= 1);
    // One Integer for x, its i64 range, the hypothesis 2x <= 1, and the goal
    // 2x <= 0.
    let statement = printed
        .iter()
        .find(|s| s.contains("(lit 2)"))
        .expect("the 2 * x obligation");
    assert!(
        statement.starts_with("(pi (global Integer) "),
        "{statement}"
    );
    assert!(
        statement.contains("(lit 9223372036854775807)"),
        "{statement}"
    );
    assert!(
        statement.contains("(app (global Integer::Pos) (lit 1))"),
        "{statement}"
    );
    assert!(statement.contains("(global Le)"), "{statement}");
}

#[test]
fn a_disjunctive_goal_becomes_or_data() {
    let (checked, printed) = statement(
        r#"
        fn either(x: i64, erased p: { x < 0 || x > 10 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} {
            let a = 20;
            either(a, _)
        }
    "#,
    );
    assert!(checked >= 1);
    assert!(
        printed.iter().any(|s| s.contains("(global Or)")),
        "{printed:?}"
    );
}

#[test]
fn narrow_integers_keep_their_range() {
    let (_, printed) = statement(
        r#"
        fn small(x: u8, erased p: { x < 300 }) -> u8 ! {} { x }
        fn main() -> i64 ! {} {
            let b: u8 = 7;
            small(b, _);
            0
        }
    "#,
    );
    assert!(
        printed.iter().any(|s| s.contains("(lit 255)")),
        "{printed:?}"
    );
}

/// Every obligation of the single-file examples translates and checks.
#[test]
fn every_example_obligation_translates_and_checks() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples");
    let mut total = 0;
    let mut entries = std::fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "kush"))
        .collect::<Vec<_>>();
    entries.sort();
    for path in entries {
        let source = std::fs::read_to_string(&path).unwrap();
        // Multi-file examples and logical-only files are checked elsewhere.
        let Ok(program) = check(&source) else {
            continue;
        };
        match check_statements(program.certificates()) {
            Ok(count) => total += count,
            Err(message) => panic!("{}: {message}", path.display()),
        }
    }
    assert!(total > 100, "only {total} obligations in the examples");
}
