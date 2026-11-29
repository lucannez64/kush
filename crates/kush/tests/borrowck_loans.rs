//! FND-BORROWCK-LOANS: the contract's accepting traces
//! (docs/borrow-model-contract.md) on both borrow checkers. The tree checker
//! must accept each program, and the loan-set checker must accept its check
//! MIR. The rejecting traces are unit tests on check MIR in
//! `mir::borrowck`, because the tree checker stops them before any MIR.
//!
//! FND-BORROWCK-SWITCH: the loan-set checker decides, and the R3
//! relaxations (docs/reference-types.md section 9) are accepted.
use kush::executable;

fn runs(source: &str, expected: i64) {
    both_accept(source);
    let program = executable::check(source).unwrap();
    let (status, _) = program.evaluate_with_stats(&mut Vec::new()).unwrap();
    assert_eq!(status, expected, "{source}");
}

fn rejects(source: &str, fragment: &str) {
    let error = executable::check(source).expect_err(source);
    assert!(
        error.message.contains(fragment),
        "expected {fragment:?}, got {error:?}\n{source}"
    );
}

fn both_accept(source: &str) {
    executable::check(source).unwrap_or_else(|error| panic!("tree checker: {error:?}\n{source}"));
    let program =
        kush::program::load_source("<input>", source).unwrap_or_else(|(_, e)| panic!("{e:?}"));
    let unlowered = executable::check_program_unlowered(&program).unwrap();
    kush::mir::loan_check(&unlowered)
        .unwrap_or_else(|reason| panic!("loan-set checker: {reason}\n{source}"));
}

#[test]
fn shared_parent_and_child_end_before_the_owner_changes() {
    both_accept(
        "fn main() -> i64 ! {alloc} {
            let mut v: Vec<i64> = Vec.new();
            v.push(1);
            let parent = &v[..];
            let child = parent.get(0);
            let n = child + 1;
            v.push(2);
            n + v.len()
        }",
    );
}

#[test]
fn an_exclusive_child_released_at_its_last_use_frees_the_parent() {
    both_accept(
        "fn tail_mut<'a>(s: &'a mut [i64]) -> &'a mut [i64] ! {} { &mut s[1..] }
        fn main() -> i64 ! {} {
            let mut values: [i64; 4] = [1, 2, 3, 4];
            let parent: &mut [i64] = &mut values[..];
            let child = tail_mut(&mut parent[..]);
            Slice.set(child, 0, 7);
            Slice.get(parent, 1)
        }",
    );
}

#[test]
fn split_halves_are_written_independently() {
    both_accept(
        "fn main() -> i64 ! {} {
            let mut a: [i64; 4] = [1, 2, 3, 4];
            let (left, right) = Slice.split_at_mut(&mut a[..], 2);
            Slice.set(left, 0, 10);
            Slice.set(right, 0, 30);
            a[0] + a[2]
        }",
    );
}

#[test]
fn a_shared_result_of_an_exclusive_borrow_lets_the_owner_be_read() {
    // BORROW-EXCL-VIEW-READ (user decision).
    both_accept(
        "struct S { n: i64 }
        impl S {
            fn m<'a>(self: &'a mut S, v: &'a [i64]) -> &'a [i64] ! {} { v }
        }
        fn main() -> i64 ! {} {
            let mut s = S { n: 1 };
            let a: [i64; 2] = [5, 6];
            let w = s.m(&a[..]);
            let k = s.n;
            Slice.get(w, 0) + k
        }",
    );
}

#[test]
fn a_nested_builtin_reborrows_its_receiver() {
    // Two-phase: the outer receiver is reserved while the argument reads it.
    both_accept(
        "fn main() -> i64 ! {} {
            let mut a: [i64; 2] = [1, 2];
            let view: &mut [i64] = &mut a[..];
            Slice.set(view, 0, Slice.get(view, 0) + 1);
            Slice.get(view, 0)
        }",
    );
}

#[test]
fn r3a_a_shared_parent_view_is_dropped_while_its_child_lives() {
    // The contract's second trace: a view owns nothing, so dropping it is
    // not an access, and the child keeps the owner's loan.
    runs(
        "fn main() -> i64 ! {} {
            let a: [i64; 3] = [1, 2, 3];
            let parent = &a[..];
            let child = &parent[1..];
            drop(parent);
            Slice.get(child, 0)
        }",
        2,
    );
    // The owner stays borrowed through the child.
    rejects(
        "fn main() -> i64 ! {alloc} {
            let mut v: Vec<i64> = Vec.new();
            v.push(1);
            v.push(2);
            let parent = &v[..];
            let child = &parent[1..];
            drop(parent);
            v.push(3);
            Slice.get(child, 0)
        }",
        "borrows it",
    );
}

#[test]
fn r3b_view_and_reference_locals_can_be_rebound() {
    runs(
        "fn main() -> i64 ! {} {
            let a: [i64; 3] = [1, 2, 3];
            let b: [i64; 2] = [7, 8];
            let mut v = &a[..];
            let x = Slice.get(v, 0);
            v = &b[..];
            x + Slice.get(v, 0)
        }",
        8,
    );
    runs(
        "struct P { n: i64 }
        fn main() -> i64 ! {} {
            let p = P { n: 1 };
            let q = P { n: 10 };
            let mut r = &p;
            let x = r.n;
            r = &q;
            x + r.n
        }",
        11,
    );
    runs(
        "fn main() -> i64 ! {} {
            let a: [i64; 4] = [1, 2, 3, 4];
            let mut v = &a[..];
            let mut total = 0;
            while v.len() > 0 {
                total = total + Slice.get(v, 0);
                v = &v[1..];
            }
            total
        }",
        10,
    );
    // Rebound to storage that ends first, and not used after it ends.
    runs(
        "fn main() -> i64 ! {} {
            let a: [i64; 2] = [5, 6];
            let mut v = &a[..];
            let mut total = Slice.get(v, 0);
            {
                let b: [i64; 2] = [7, 8];
                v = &b[..];
                total = total + Slice.get(v, 0);
            }
            total
        }",
        12,
    );
}

#[test]
fn r3b_a_rebound_view_borrows_its_new_storage() {
    // The new referent is borrowed from the assignment on.
    rejects(
        "fn main() -> i64 ! {alloc} {
            let mut owner: Vec<i64> = Vec.new();
            owner.push(1);
            let a: [i64; 2] = [5, 6];
            let mut v = &a[..];
            v = &owner[..];
            owner.push(2);
            Slice.get(v, 0)
        }",
        "borrows it",
    );
    rejects(
        "struct P { n: i64 }
        fn main() -> i64 ! {} {
            let mut p = P { n: 1 };
            let q = P { n: 10 };
            let mut r = &q;
            r = &p;
            p = P { n: 3 };
            r.n
        }",
        "borrows it",
    );
    // Used after its new storage ends: the loan-set checker rejects it
    // where the storage ends.
    rejects(
        "fn main() -> i64 ! {} {
            let a: [i64; 2] = [5, 6];
            let mut v = &a[..];
            {
                let b: [i64; 2] = [7, 8];
                v = &b[..];
            }
            Slice.get(v, 0)
        }",
        "cannot end the storage of this value while a shared borrow of it is live",
    );
    // A function returns its rebound view only within its bounds (R4).
    rejects(
        "pub fn f<'a, 'b>(x: &'a [i64], y: &'b [i64]) -> &'a [i64] ! {} {
            let mut v = x;
            v = y;
            v
        }
        fn main() -> i64 ! {} { 0 }",
        "needs the outlives bound 'b: 'a'",
    );
}

#[test]
fn r3c_references_are_released_at_their_last_use() {
    runs(
        "struct S { a: i64, b: i64 }
        fn main() -> i64 ! {alloc} {
            let mut s = S { a: 1, b: 2 };
            let r = &mut s;
            r.a = 5;
            s = S { a: s.a, b: 7 };
            let mut v: Vec<i64> = Vec.new();
            let w = &mut v;
            w.push(3);
            v.push(4);
            let k = if s.a > 0 { &mut s } else { &mut s };
            k.b = k.b + 1;
            s.a + s.b + v.len()
        }",
        15,
    );
    rejects(
        "fn main() -> i64 ! {} {
            let mut x = 1;
            let r = &x;
            x = 2;
            *r
        }",
        "borrows it",
    );
}

#[test]
fn a_view_rebuilt_in_each_loop_iteration_is_released_each_time() {
    both_accept(
        "fn main() -> i64 ! {} {
            let mut counts: [i64; 2] = [0, 0];
            let mut i = 0;
            while i < 2 {
                let view: &mut [i64] = &mut counts[..];
                Slice.set(view, i, 1);
                i = i + 1;
            }
            counts[0] + counts[1]
        }",
    );
}
