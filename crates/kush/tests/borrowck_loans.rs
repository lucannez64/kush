//! FND-BORROWCK-LOANS: the contract's accepting traces
//! (docs/borrow-model-contract.md) on both borrow checkers. The tree checker
//! must accept each program, and the loan-set checker must accept its check
//! MIR. The rejecting traces are unit tests on check MIR in
//! `mir::borrowck`, because the tree checker stops them before any MIR.
use kush::executable;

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
