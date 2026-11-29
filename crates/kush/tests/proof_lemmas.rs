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

// --- PROOF-LEMMAS-REM: `x % k` for a constant k > 0 -------------------------

const REMAINDERS: &str = r#"
    fn bounded(x: i64, erased p: { x % 8 < 8 && x % 8 > -8 }) -> i64 ! {} { x % 8 }
    fn index(i: i64, erased p: { 0 <= i && i < 8 }) -> i64 ! {} { i }
    fn main() -> i64 ! {} {
        let a = -13;
        let r = a % 8;
        let b = if r >= 0 { index(r, _) } else { 0 - r };
        bounded(a, _) * 10 + b
    }
"#;

#[test]
fn a_remainder_bound_is_proved_from_context() {
    // -13 % 8 is -5 (truncated); the branch takes 0 - r = 5.
    assert_eq!(value(REMAINDERS), -45);
}

#[test]
fn a_remainder_has_only_its_range() {
    rejects(
        r#"
        fn tight(x: i64, erased p: { x % 8 < 7 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { let a = 13; tight(a, _) }
    "#,
        "cannot prove 'x % 8 < 7'",
    );
    rejects(
        r#"
        fn tight(x: i64, erased p: { x % 8 < 7 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { tight(15, _) }
    "#,
        "cannot prove",
    );
}

#[test]
fn remainder_statements_check_in_the_kernel() {
    let program = check(REMAINDERS).unwrap();
    let certificates = program.certificates();
    assert!(kush::refinement_kernel::check_statements(certificates).unwrap() >= 2);
    assert!(
        certificates
            .iter()
            .map(|c| kush::exchange::term_sexp(&c.kernel_statement()).to_string())
            .any(|s| s.contains("(global rem)")),
    );
}

#[test]
fn std_integers_rem_is_the_truncated_remainder() {
    let source = r#"
        use std.integers.Integer;
        use std.integers.rem;
        total fn a() -> Eq<Integer, rem<Integer.Pos<13>, Integer.Pos<8>>, Integer.Pos<5>> ! {} {
            refl::<Integer>(Integer.Pos(5))
        }
        total fn b() -> Eq<Integer, rem<Integer.NegSucc<12>, Integer.Pos<8>>, Integer.NegSucc<4>> ! {} {
            refl::<Integer>(Integer.NegSucc(4))
        }
        total fn c() -> Eq<Integer, rem<Integer.Pos<16>, Integer.NegSucc<7>>, Integer.Pos<0>> ! {} {
            refl::<Integer>(Integer.Pos(0))
        }
        fn main() -> i64 ! {} { 0 }
    "#;
    assert_eq!(value(source), 0);
    rejects(
        &source.replace(
            "Integer.Pos<5>> ! {} {\n            refl::<Integer>(Integer.Pos(5))",
            "Integer.Pos<4>> ! {} {\n            refl::<Integer>(Integer.Pos(4))",
        ),
        "mismatch",
    );
}
