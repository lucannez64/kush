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
        fn caller(a: i64) -> i64 ! {} { root(a, _) }
        fn main() -> i64 ! {} { caller(3) }
    "#,
        "cite a lemma of type `total fn lemma(x: Integer) -> Le<Integer.Pos<0>, mul<x, x>> ! {}`",
    );
}

#[test]
fn a_product_of_constants_folds() {
    let source = r#"
        fn root(x: i64, erased p: { x * x >= 0 }) -> i64 ! {} { x }
        fn main() -> i64 ! {} { root(3, _) }
    "#;
    assert_eq!(value(source), 3);
}

#[test]
fn a_lemma_that_does_not_apply_is_rejected() {
    // sq_nonneg is about a * a; nothing here is a square.
    rejects(
        r#"
        use std.integers.sq_nonneg;
        fn pos(x: i64, y: i64, erased p: { x * y >= 0 }) -> i64 ! {} { x }
        fn caller(a: i64, b: i64) -> i64 ! {} { pos(a, b, sq_nonneg) }
        fn main() -> i64 ! {} { caller(3, 4) }
    "#,
        "its type is not `total fn lemma(x: Integer, y: Integer) -> Le<Integer.Pos<0>, mul<x, y>> ! {}`",
    );
}

/// PROOF-LEMMAS-FACTS: a lemma that is not the statement combines with the
/// facts at the call.
#[test]
fn a_scaled_square_follows_from_the_square_lemma() {
    let source = r#"
        use std.integers.sq_nonneg;
        fn root(x: i64, erased p: { 2 * x * x >= 0 }) -> i64 ! {} { x }
        fn caller(a: i64) -> i64 ! {} { root(a, sq_nonneg) }
        fn main() -> i64 ! {} { caller(5) }
    "#;
    assert_eq!(value(source), 5);
}

#[test]
fn a_computed_square_is_a_fact_for_the_lemma() {
    let source = r#"
        use std.integers.sq_nonneg;
        fn nonneg(x: i64, erased p: { x >= 0 }) -> i64 ! {} { x }
        fn square(a: i64, erased q: { 0 <= a && a <= 100 }) -> i64 ! {} {
            let s = a * a;
            nonneg(s, sq_nonneg)
        }
        fn main() -> i64 ! {} { square(7, _) }
    "#;
    assert_eq!(value(source), 49);
    // Without the lemma the solver knows s == a * a, but not its sign.
    rejects(
        &source.replace("nonneg(s, sq_nonneg)", "nonneg(s, _)"),
        "cannot prove",
    );
}

#[test]
fn a_lemma_premise_is_proved_from_the_facts() {
    // The premise 1 <= a must hold at the call for the conclusion to count.
    let source = r#"
        use std.integers.Integer;
        use std.integers.Le;
        use std.integers.mul;
        use std.integers.sq_nonneg;
        total fn positive_square(a: Integer, h: Le<Integer.Pos<1>, a>) -> Le<Integer.Pos<0>, mul<a, a>> ! {} {
            sq_nonneg(a)
        }
        fn nonneg(x: i64, erased p: { x >= 0 }) -> i64 ! {} { x }
        fn square(a: i64) -> i64 ! {} {
            if a >= 1 { nonneg(a * a, positive_square) } else { 0 }
        }
        fn main() -> i64 ! {} { square(6) }
    "#;
    assert_eq!(value(source), 36);
    rejects(
        &source.replace("if a >= 1 {", "if a >= 0 {"),
        "its instances on the terms here do not let the solver prove it",
    );
}

#[test]
fn bool_ne_and_length_statements_are_written_out() {
    rejects(
        r#"
        use std.integers.sq_nonneg;
        fn flag(b: Bool, erased p: { b }) -> i64 ! {} { 0 }
        fn caller(c: Bool) -> i64 ! {} { flag(c, sq_nonneg) }
        fn main() -> i64 ! {} { caller(true) }
    "#,
        "`total fn lemma(b: Bool) -> Eq<Bool, b, true> ! {}`",
    );
    rejects(
        r#"
        use std.integers.sq_nonneg;
        fn apart(x: i64, y: i64, erased p: { x != y }) -> i64 ! {} { 0 }
        fn caller(a: i64, b: i64) -> i64 ! {} { apart(a, b, sq_nonneg) }
        fn main() -> i64 ! {} { caller(1, 2) }
    "#,
        "`total fn lemma(x: Integer, y: Integer) -> Ne<x, y> ! {}`",
    );
}

#[test]
fn a_ne_lemma_is_cited_directly() {
    let source = r#"
        use std.integers.Integer;
        use std.integers.Lt;
        use std.integers.Ne;
        use std.integers.Or;
        use std.integers.mul;
        use std.integers.sq_nonneg;
        total fn square_not_minus_one(x: Integer) -> Ne<mul<x, x>, Integer.NegSucc<0>> ! {} {
            Or.Right::<Lt<mul<x, x>, Integer.NegSucc<0>>, Lt<Integer.NegSucc<0>, mul<x, x>>>(sq_nonneg(x))
        }
        fn odd(x: i64, erased p: { x * x != -1 }) -> i64 ! {} { x }
        fn caller(a: i64) -> i64 ! {} { odd(a, square_not_minus_one) }
        fn main() -> i64 ! {} { caller(4) }
    "#;
    assert_eq!(value(source), 4);
}

#[test]
fn a_length_lemma_is_cited_directly() {
    let source = r#"
        use std.integers.Integer;
        total fn same(len_v: Integer) -> Eq<Integer, len_v, len_v> ! {} { refl::<Integer>(len_v) }
        fn sized(v: &Vec<i64>, erased p: { Vec.len(v) == Vec.len(v) }) -> i64 ! {} { v.len() }
        fn main() -> i64 ! {alloc} {
            let v: Vec<i64> = Vec.push(Vec.new(), 1);
            sized(&v, same)
        }
    "#;
    assert_eq!(value(source), 1);
}

#[test]
fn a_product_hypothesis_is_a_fact_of_the_body() {
    // The callee's product precondition is a fact about the same product
    // term in its body.
    let source = r#"
        use std.integers.sq_nonneg;
        fn take(y: i64, erased p: { y * y >= 0 }) -> i64 ! {} { y }
        fn root(x: i64, erased p: { x * x >= 1 }) -> i64 ! {} { take(x, _) }
        fn main() -> i64 ! {} { root(2, _) }
    "#;
    assert_eq!(value(source), 2);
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
fn a_remainder_has_the_sign_of_its_base() {
    let source = r#"
        fn slot(i: i64, erased p: { 0 <= i && i < 8 }) -> i64 ! {} { i }
        fn down(i: i64, erased p: { i <= 0 && i > -8 }) -> i64 ! {} { i }
        fn pick(a: i64) -> i64 ! {} {
            if a >= 0 { slot(a % 8, _) } else { down(a % 8, _) }
        }
        fn main() -> i64 ! {} { pick(29) * 10 + pick(-13) }
    "#;
    // 29 % 8 = 5 and -13 % 8 = -5.
    assert_eq!(value(source), 45);
    let program = check(source).unwrap();
    assert!(kush::refinement_kernel::check_statements(program.certificates()).unwrap() >= 2);
}

#[test]
fn a_remainder_sign_needs_its_base_sign() {
    rejects(
        r#"
        fn slot(i: i64, erased p: { 0 <= i && i < 8 }) -> i64 ! {} { i }
        fn pick(a: i64) -> i64 ! {} { slot(a % 8, _) }
        fn main() -> i64 ! {} { pick(3) }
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
