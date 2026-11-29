//! PROOF-LEMMAS: a call may cite a total fn lemma instead of `_` for an
//! erased proposition the linear solver cannot prove (docs/proof-systems.md,
//! option P-A stage 3). The kernel checks that the lemma's type is the
//! proposition's statement over `std.integers`.
use kush::executable::check;

fn value(source: &str) -> i64 {
    let program = check(source).unwrap_or_else(|error| panic!("{error:?}\n{source}"));
    program.evaluate(&mut Vec::new()).unwrap()
}

fn rejects(source: &str, fragment: &str) {
    let error = check(source).unwrap_err();
    assert!(
        error.message.contains(fragment),
        "expected {fragment:?}, got {:?}",
        error.message
    );
}

#[test]
fn the_std_square_lemma_discharges_a_product_obligation() {
    let source = r#"
        use std.integers.sq_nonneg;
        fn root(x: i64, erased p: { x * x >= 0 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { root(-3, sq_nonneg) + root(4, sq_nonneg) }
    "#;
    assert_eq!(value(source), 1);
}

#[test]
fn a_program_lemma_over_std_integers_is_accepted() {
    let source = r#"
        use std.integers.Integer;
        use std.integers.Le;
        use std.integers.mul;
        use std.integers.sq_nonneg;
        total fn square(a: Integer) -> Le<Integer.Pos<0>, mul<a, a>> ! {} { sq_nonneg(a) }
        fn root(x: i64, erased p: { x * x >= 0 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { root(5, square) }
    "#;
    assert_eq!(value(source), 5);
}

#[test]
fn the_solver_failure_suggests_the_lemma_type() {
    rejects(
        r#"
        fn root(x: i64, erased p: { x * x >= 0 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { root(3, _) }
    "#,
        "cite a lemma of type `total fn lemma(x: Integer) -> Le<Integer.Pos<0>, mul<x, x>> ! {}`",
    );
}

#[test]
fn a_lemma_of_another_statement_is_rejected() {
    rejects(
        r#"
        use std.integers.sq_nonneg;
        fn pos(x: i64, y: i64, erased p: { x * y >= 0 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { pos(3, 4, sq_nonneg) }
    "#,
        "it needs the type `total fn lemma(x: Integer, y: Integer) -> Le<Integer.Pos<0>, mul<x, y>> ! {}`",
    );
    rejects(
        r#"
        use std.integers.sq_nonneg;
        fn root(x: i64, erased p: { 2 * x * x >= 0 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { root(5, sq_nonneg) }
    "#,
        "scale<Integer.Pos<2>, mul<x, x>>",
    );
}

#[test]
fn a_lemma_cannot_stand_for_a_bool_proposition() {
    rejects(
        r#"
        use std.integers.sq_nonneg;
        fn flag(b: Bool, erased p: { b }) -> i64 ! {} { 0 }
        fn main() -> i64 ! {} { flag(true, sq_nonneg) }
    "#,
        "a lemma cannot be cited for a proposition with Bool atoms yet",
    );
}

#[test]
fn a_product_hypothesis_only_weakens_the_body() {
    // The callee cannot use its product precondition, but linear facts
    // around it still hold.
    let source = r#"
        use std.integers.sq_nonneg;
        fn take(x: i64, erased p: { x >= 0 }) -> i64 ! {} { x }
        fn root(x: i64, erased p: { x * x >= 0 && x >= 0 }) -> i64 ! {} { take(x, _) }
        fn main() -> i64 ! {} { if 2 >= 0 { 0 } else { 1 } }
    "#;
    assert_eq!(value(source), 0);
}
