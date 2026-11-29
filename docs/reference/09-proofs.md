# 9. Proofs

Kush has two proof systems that do not yet talk to each other
([proof-systems.md](../proof-systems.md)). **Arithmetic facts** are proved
automatically about the running program; the **logical kernel** checks
explicit proofs about mathematical values. The kernel goes behind the
arithmetic facts (decided, P-A). A precondition the solver cannot prove may
be discharged by a kernel lemma ([below](#lemmas)). Planned: the kernel
checking the solver's certificates (FND-PROOF-TRUST).

## Arithmetic facts

A proposition `{ ... }` is a combination (`&&`, `||`, `!`, `!=`) of linear
integer comparisons over locals, parameters, constants, `Bytes.len(x)` /
`Slice.len(x)` / `Vec.len(x)`, record field paths and enum tests.

- **Remainders:** `x % k` for a constant `k > 0` is a value the solver
  knows by its range and sign. `%` is truncated, so:
  - the range is `-(k-1) ..= k-1`;
  - the remainder is `>= 0` when `x >= 0`, and `<= 0` when `x <= 0`.

  So `if a >= 0 { slot(a % 8, _) }` proves `0 <= a % 8 < 8`.
- **Products:** `x * y` of two values is a term the solver tracks, and an
  erased precondition may mention one. The solver knows its range when both
  factors have a bounded type (`u8 * u8` is `0 ..= 65025`); anything more
  about its sign or size comes from a [lemma](#lemmas). A product with a
  constant is ordinary scaling.
- **Outside the fragment:** `/` and floats.

```kush eval
fn slot(i: i64, erased p: { 0 <= i && i < 8 }) -> i64 ! {} { i }

fn main() -> Unit ! {io} {
    let a = 29;
    let r = a % 8;
    if r >= 0 {
        print_i64(slot(r, _));   // r < 8 from the range of a % 8
    }
}
```

```output
5
```

### Erased preconditions

An `erased` parameter is a proof obligation for the caller. The caller writes
`_` and the compiler proves it from the facts known at the call: branch
conditions, guards, loop conditions, early exits, earlier preconditions and
`ensures`. Proofs have no run-time representation.

```kush eval
fn digit(n: i64, erased q: { 0 <= n && n < 10 }) -> i64 ! {} { n + 48 - 48 }

fn main() -> Unit ! {io} {
    let x = 7;
    if x >= 0 && x < 10 {
        print_i64(digit(x, _));
    }
}
```

```output
7
```

```kush reject
fn digit(n: i64, erased q: { 0 <= n && n < 10 }) -> i64 ! {} { n }
fn main() -> i64 ! {} { let x = 12; digit(x, _) }
// error: cannot prove
```

```kush reject
fn nonneg(x: i64, erased q: { x >= 0 }) -> i64 ! {} { x }
fn square(a: i64, erased q: { 0 <= a && a <= 100 }) -> i64 ! {} {
    let s = a * a;
    nonneg(s, _)
}
fn main() -> i64 ! {} { square(3, _) }
// error: cannot prove 'x >= 0'
```

When the prover fails, either a run-time check establishes the fact
(`if s >= 0 { ... }`), or the precondition itself is stated so that a lemma
proves it.

### Lemmas

Instead of `_`, a call may cite a `total fn` lemma whose type is the
precondition's statement over the integers of `std.integers`:

```text
total fn lemma(x: Integer, ..) -> Le<Integer.Pos<0>, mul<x, x>> ! {}
```

- **Binders:** one `Integer` per parameter the precondition mentions, in
  parameter order.
- **Atoms**, as written: `l <= r` is `Le<l, r>`, `l < r` is `Lt<l, r>`,
  `l >= r` is `Le<r, l>`, `l > r` is `Lt<r, l>`, and `l == r` is
  `Eq<Integer, l, r>`.
- **Sides:** `x`, `mul<x, y>`, `scale<c, ..>` for a coefficient, and
  `add<.., c>` for a constant.
- **Connectives:** `&&` is `And<..>` and `||` is `Or<..>`.

The kernel checks that the lemma has exactly that type. The lemma holds for
every integer, so it holds for the arguments. When `_` fails on a product,
the error names the type to cite. `std.integers` provides `sq_nonneg`, which
proves `x * x >= 0`:

```kush eval
use std.integers.sq_nonneg;

fn root(x: i64, erased p: { x * x >= 0 }) -> i64 ! {} { x }

fn main() -> Unit ! {io} {
    print_i64(root(-3, sq_nonneg));
}
```

```output
-3
```

```kush reject
fn root(x: i64, erased p: { x * x >= 0 }) -> i64 ! {} { x }
fn caller(a: i64) -> i64 ! {} { root(a, _) }
fn main() -> i64 ! {} { caller(3) }
// error: cite a lemma of type `total fn lemma(x: Integer) -> Le<Integer.Pos<0>, mul<x, x>> ! {}`
```

More forms in a cited lemma's type:

- A remainder is `rem<x, Integer.Pos<k>>`, and `l != r` is `Ne<l, r>`.
- A Bool parameter used as an atom is a `Bool` binder, with `b` written
  `Eq<Bool, b, true>`.
- The length of a buffer parameter `xs` is an `Integer` binder `len_xs`.

**Lemmas combine with the facts.** A product of two values is a term the
solver tracks, so `let s = a * a` records `s == a * a`. When a cited lemma's
type is not the precondition's statement, the compiler instantiates it on
the products and remainders at the call. The type must be
`Π (x..: Integer). premise → .. → conclusion` over `std.integers`' `Le`,
`Lt`, `Ne`, `Eq`, `And` and `Or`. For each instance whose premises the
solver proves there, the conclusion becomes a fact, and then the solver
proves the precondition:

```kush eval
use std.integers.sq_nonneg;

fn nonneg(x: i64, erased p: { x >= 0 }) -> i64 ! {} { x }

fn square(a: i64) -> i64 ! {} {
    let s = a * a;
    nonneg(2 * s + 1, sq_nonneg)   // a * a >= 0 is a fact here
}

fn main() -> Unit ! {io} {
    print_i64(square(7));
}
```

```output
99
```

### Checks the prover removes

Indexing (`a[i]`, `v.get(i)`) and checked arithmetic keep a run-time check
unless the facts prove it unnecessary. `Slice.at(v, i, _)`,
`Bytes.at(b, i, _)` and `Vec.at(v, i, _)` *require* the proof and never
check. `KUSH_PROOF_REPORT=1` prints how many accesses were proved and
checked; `kush fuzz` generates inputs aimed at the checks that remain
([proof-fuzz.md](../proof-fuzz.md)). `KUSH_KEEP_PROVED_CHECKS=1` builds
a program as if its proofs removed nothing (the proofs are still checked),
to measure what they buy ([benchmarks/proofs](../../benchmarks/proofs/README.md)).

```kush eval
fn third(v: &[i64]) -> i64 ! {} {
    if v.len() > 2 { Slice.at(v, 2, _) } else { 0 }
}

fn main() -> Unit ! {io} {
    let a: [i64; 3] = [1, 2, 3];
    print_i64(third(&a[..]));
}
```

```output
3
```

### Postconditions and invariants

`ensures` clauses state facts about the result; they are proved at every
return and given to every caller. `ensures result => { P }` and `ensures
!result => { P }` describe a `Bool` result, and `ensures Variant(x) => { P }`
an enum result. A predicate (a `Bool` function with exactly a `result` and a
`!result` clause) may be used inside propositions.

```kush eval
fn clamp(x: i64) -> i64 ! {} ensures { 0 <= result && result <= 255 } {
    if x < 0 { 0 } else if x > 255 { 255 } else { x }
}

fn byte(n: i64, erased q: { 0 <= n && n <= 255 }) -> i64 ! {} { n }

fn main() -> Unit ! {io} {
    print_i64(byte(clamp(300), _));
}
```

```output
255
```

A `while` loop may state an invariant, proved on entry and preserved by the
body: `while i < n invariant { 0 <= i && i <= n } { ... }`.

### Length-refined vectors

A `Vec` field or `&Vec` / `&mut Vec` parameter may promise a minimum
length, `data: Vec<u8> where len >= 64`. Construction checks it once,
nothing can shorten the vector, and indexing uses it as a fact
([places.md](../places.md#length-refined-fields)).

### What is trusted

The solver's certificates are rechecked by `facts::verify`. The compiler's
fact collection (which facts hold at each point) and `facts::verify` are
trusted alongside the kernel.

## The logical kernel

`total fn`, `total enum`, `prop` and type aliases are checked by a dependent
type theory: universes `Type<u>`, an impredicative `Prop` with proof
irrelevance, dependent functions, `Nat` with induction and large literals,
`Eq<A, x, y>` with `refl`, transport and `J`, and positive indexed data with
dependent elimination ([kernel.md](../kernel.md)). Logical definitions have
no run-time code; they are erased.

```kush
type ConstantNat<n: Nat> = Nat;

total fn add_step(n: Nat, acc: Nat) -> Nat ! {} { Nat.succ(acc) }

total fn add(n: Nat, m: Nat) -> Nat ! {} {
    Nat.induct(ConstantNat, m, add_step, n)
}

total fn two_plus_three() -> Eq<Nat, add<2, 3>, 5> ! {} {
    refl::<Nat>(5)
}

fn main() -> i64 ! {} { 0 }
```

Every argument is explicit: there are no implicit arguments, no proof
search and no tactics in the compiler. Recursion goes through eliminators.

An executable function may take a kernel proposition as an erased
parameter. Run-time `i64`, `Bool` and `Unit` values may appear in it as
symbols; the caller passes a named proof, never `_`:

```kush eval
total fn zero_is_zero() -> Eq<i64, 0, 0> ! {} { refl::<i64>(0) }

fn keep(n: i64, erased same: Eq<i64, n, n>) -> i64 ! {} { n }

fn main() -> Unit ! {io} {
    let five: i64 = 5;
    print_i64(keep(five, refl::<i64>(five)) + keep(0, zero_is_zero()));
}
```

```output
5
```

The kernel cannot state facts about machine arithmetic. Apart from a
[lemma](#lemmas) named at the call, a kernel proof cannot discharge an
arithmetic precondition:

```kush reject
total fn t() -> Eq<i64, 0, 0> ! {} { refl::<i64>(0) }
fn f(x: i64, erased q: { x >= 0 }) -> i64 ! {} { x }
fn main() -> i64 ! {} { f(5, t()) }
// error: an erased argument must be '_'
```
