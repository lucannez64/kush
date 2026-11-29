# Bidirectional inference with unification variables

Status: **accepted** (FND-INFER-DESIGN). On 2026-11-29 the user took every
recommendation in section 7: I1 a call-nest `IType`, I2 first-use inference
for `let`, and I3 soft literals. It designs
[foundations-review.md](foundations-review.md) section 6. The implementation
node is FND-INFER-ARGS (steps 1-4), plus INFER-LET (step 5).
FND-INFER-REFS also needs FND-REF-POSITIONS
([reference-types.md](reference-types.md)).

## 1. Today

A generic call is checked by `Checker::infer` (`executable/unification.rs`):

1. If there is an expected result type, it is unified with the declared
   result first. Bindings of structural row variables are set aside as
   hints, so a wider expected record does not fix them.
2. Each argument is checked in order:
   - When its declared type is fully known under the substitution so far, it
     is checked against that type.
   - Otherwise it is checked with **no expected type at all**, and its type
     is then matched against the declared pattern (`unify`, with the union,
     indexed-union and row machinery).
3. Unannotated noncapturing lambda arguments are postponed until the other
   arguments are checked (I-LAMBDA-INFER).
4. A variable left unsolved is "cannot infer type parameter 'T'".

Expected types are whole `Type`s, with no holes. `Type` is interned eagerly,
and interning a record, enum or vector computes its layout, so a type cannot
hold an unknown part. Two consequences follow:

- A partly known expectation is dropped. An argument `Opt.None` for a
  parameter `Opt<T>` gets nothing, even when a later argument fixes `T`. Here
  `first<T>(o: Opt<T>, d: T)` fails on `first(Opt.None, 3)` when there is no
  result hint ("generic constructor needs an expected enum type").
- Builtins such as `Vec.push`, `Vec.new` and `Box.new` have hand-written
  checks that read only a whole expected type. So
  `let v: Vec<i64> = Vec.push(Vec.new(), 7)` fails: the result hint never
  reaches the inner `Vec.new()`.

The inference prototype ([inference-prototype.md](inference-prototype.md))
settled the limits: inference stays local, never inserts a union coercion,
never picks between owning and borrowed, and is bounded.

## 2. The model

The model is local bidirectional checking, with unification variables that
live for one **call nest**: a maximal tree of calls, constructors and
literals in argument position. They are solved before any `Type` is
interned, so the checked tree never holds a variable.

```text
IType = Known(Type)                 -- a whole checked type
      | Var(v)                      -- a unification variable (union-find)
      | Lit(v, Int | Float)         -- a numeric literal's variable, defaulted at the end
      | App(Head, [IType])          -- Vec, Box, Array(n), Tuple(k), a nominal enum or record, an arrow
```

**Instantiation.** A generic callee's type, const and effect parameters
become fresh variables. Their binding in `Subst` becomes an `IType`, which may
point at variables of the caller's call nest. "Solved across the call" means
this: the parameter `T` of `first` and the hole in `Opt<?>` are one variable.

**Shapes.** A new pass, `shape(expr, expected: IType) -> IType`, runs over
the arguments before they are checked. It covers the forms whose type depends
on the expectation:

| Form | Shape |
| --- | --- |
| integer or float literal | `Lit(v)`, unified with the expectation |
| `Enum.Variant(args..)`, `Enum.Variant`, record literal, tuple, array literal | `App(the type, shapes of the fields)` |
| `Vec.new`, `Vec.with_capacity`, and the other builtins with a declared generic signature (step 3) | the signature's result with fresh variables |
| a call to a generic function or method | the same, recursively: instantiate, shape the arguments, return the result |
| an unannotated lambda | `App(arrow, Var per missing parameter or result)` |
| anything else: names, field reads, blocks, `if`, `match`, non-generic calls | checked for real, with the expectation if it is `Known`, otherwise none, as today. The checked `Expr` is kept, and the final pass reuses it |

Anything in the last row is checked exactly once, so the pass costs
nothing beyond the shape forms, and side effects (effect requirements, slots,
temporaries) happen once.

**Solving.** Constraints are `(declared pattern, IType)`:

- When the `IType` is `Known`, the constraint goes to the existing `unify`
  unchanged, so unions, indexed unions, rows, lengths and effects keep their
  current behavior and diagnostics.
- Otherwise it is a structural union-find unification with an occurs check.
  A recursive type is an error, per the prototype's finding 4.
- A union or row pattern against a type that still has variables is
  deferred until the variables are solved. If it is still blocked at the
  end, it is an error that asks for the annotation.
- Numeric literals are soft. A literal variable takes whatever its other
  constraints say, and defaults to `i64` or `f64` only if none says anything.
  The argument order then no longer matters: `first(3, o_u8)` gets `T = u8`,
  just like `first(o_u8, 3)`.
- The expected result keeps its place in today's order: first, with rows set
  aside. This matters where it is a union: today the arguments are checked
  against that union, and they still are.

**The final pass.** Each argument is checked with its expectation made whole
(`zonk`), by the same code as today. An argument already checked by the shape
pass is reused and coerced to the expectation, as today's `wanted` path does.
A variable unsolved at the end gives today's diagnostic, with the same
wording.

**Budget.** The shape pass visits each node at most once. Unification is
near-linear, with a fixed step budget like the prototype's, and exhausting it
is a diagnostic, never acceptance.

## 3. What does not change

- Bodies are still checked once per erased instance. There is no
  let-polymorphism and no first-class polymorphic value (prototype decision 2).
- No union is ever introduced by inference. A union only comes from an
  annotation or an expected type.
- Inference never chooses between owning and borrowed, or graded and
  ungraded. Until FND-INFER-REFS, a variable solved to a reference type is
  still rejected with today's message.
- Effect rows are solved by `solve_effect_constraints` once the types are
  known, as today.
- Evaluation order is the source order. Only the checking order changes, as
  with the postponed lambdas.

## 4. The review's examples

| Program | Today | After |
| --- | --- | --- |
| `let v: Vec<i64> = Vec.push(Vec.new(), 7)` | cannot infer the element type | the result hint unifies `Vec<?t>` with `Vec<i64>`, and `Vec.new()` shapes to `Vec<?t>` |
| `let x = first(Opt.None, 3)` | generic constructor needs an expected enum type | `Opt<?t>` from the first argument, then `?t := Lit`, which defaults to `i64` |
| `let b: u8 = 4; both(3, b)` with `both<T>(a: T, b: T)` | type mismatch: expected i64, found u8 | the literal is soft: `T = u8` |
| `let v: Vec<Vec<i64>> = wrap(Vec.new())` | accepted (the result hint fixes `T` first) | unchanged |
| `pick(s.as_str())` | cannot infer type parameter 'T' of 'pick' | needs FND-INFER-REFS: `T := &'r str`, whose region comes from the argument's slot |

## 5. FND-INFER-REFS

Once references can stand where a type parameter does (FND-REF-POSITIONS),
`App(Ref(borrow), [pointee])` is one more head. A variable solved to a
reference type takes the argument's region slots. The call site then
substitutes them into the callee's region-annotated signature, as section 3
of [reference-types.md](reference-types.md) describes. Inference still never
turns an owner into a borrow: the head comes from the argument.

## 6. Steps

1. **INFER-TERMS**: add `IType`, union-find, the occurs check, literal
   variables and the budget, with unit tests. **Done when** the solver's own
   tests pass.
   *As built:* `executable/itype.rs`.
   - `Solver::fresh` and `Solver::literal` make variables, and `unify`
     unifies two `IType`s.
   - `has_free` reports whether a type still has a free variable, and
     `zonk` returns the whole `Type`, defaulting literals.
   - The solver reaches interned types only through the `Shapes` trait, so
     its ten unit tests run on a fake.
   - Every unification and zonk node costs one step of a 100,000-step budget.
   *As built (INFER-SHAPES):* `executable/shapes.rs` runs before the argument
   loop of `infer_inner`, when no `::<..>` is given.
   - **Shaped arguments:** numeric literals (soft), `true`/`false`, locals,
     tuples, generic constructors (payloads unified with their declared
     field types), and non-generic constructors.
   - **Pattern heads:** `Vec`, `Box`, tuples, and generic data without
     lifetime or const parameters.
   - **When a variable is fixed:** only when every argument whose declared
     type mentions it was shaped and all of them agree exactly. Any
     unification failure drops the whole pre-pass.
   - **Accepted programs keep their types:** today such a variable is fixed
     to the same type, or not at all.
   - **Not shaped:** a block, call, field or other argument is checked as
     before, which keeps "cannot infer" where it is the only argument fixing
     a variable. Section 2's reuse of checked fallbacks is left out.
     Lifting that limit means checking those arguments in the pre-pass and
     reusing the result.

   *As built (INFER-BUILTINS):* `Vec.new`, `Vec.with_capacity`, `Vec.push`
   and `Box.new` have shapes, with the signatures
   `Vec.new<T>() -> Vec<T>`, `Vec.with_capacity<T>(i64) -> Vec<T>`,
   `Vec.push<T>(Vec<T>, T) -> Vec<T>` and `Box.new<T>(T) -> Box<T>`.
   - A `Vec.push` whose receiver is `Vec.new()` or `Vec.with_capacity(n)`
     checks that receiver against the `Vec<T>` solved from the expected
     result and the pushed value. Today such a receiver is always "cannot
     infer the element type", so no accepted program changes.
   - The other `Vec.*` operations borrow their receiver, so it already has a
     type.
   - `Array.fill` and the `Option`/`Result` helpers were not needed by any
     probe, and stay as they were.

   *As built (INFER-LAMBDAS, narrowed by the user on 2026-11-29):* `Head::Arrow(n)`
   has the parameter types, then the result.
   - **What is unified:** a declared `fn(..) -> R` and the decomposed `Fn`
     and `Once` types unify through it. A lambda argument shapes to its
     written parameter and result types, with a fresh variable for each it
     omits, so `over(Opt.None, fn(x: i64) -> i64 ! {} { x })` fixes `T`.
   - **What is not:** effect rows, grades and the callable kind stay with the
     ordinary path. A graded lambda parameter is not shaped. A variable bound
     to a whole arrow is never rebuilt into a `Type`: it is left unfixed,
     not a failure of the pre-pass.
   - **Postponement stays:** an unannotated lambda is still checked after the
     arguments that fix its types.
2. **INFER-SHAPES**: the shape pass for literals, constructors, records,
   tuples, arrays and generic calls, wired into `infer_inner` where an
   argument's declared type mentions an unsolved variable. **Done when**
   `first(Opt.None, 3)` and `first(3, o_u8)` are accepted, and the whole suite
   and `check-reference.py --native` pass unchanged.
3. **INFER-BUILTINS**: declared generic signatures, used by the shape pass,
   for the builtins whose checks read an expected element type: `Vec.*`,
   `Box.*`, `Array.fill`, `Option`/`Result` helpers. The hand-written checks
   stay for the final pass. **Done when** `Vec.push(Vec.new(), 7)` is
   accepted with a result hint, and the collections diagnostics are
   unchanged.
4. **INFER-LAMBDAS**: unannotated lambda parameters become variables in
   their shape, which replaces the postponement. **Done when**
   `lambda_inference.rs` and the lambda corpus are unchanged, and a lambda
   whose parameter is fixed by a later argument is accepted.
5. **INFER-LET** (decision I2): a `let` without annotation whose initializer
   leaves variables takes them from the binding's first use.
   *As built:* `Checker::let_first_use` (`executable/shapes.rs`).
   - **When it runs:** for a single-name `let` whose value shapes with a
     free variable (`Vec.new()`).
   - **The search:** a bounded walk (10,000 nodes, depth 256) finds the
     binding's first use in evaluation order. An assignment's right side
     comes first.
   - **Uses that count:** `x.push(e)`, `Vec.push(x, e)`,
     `Vec.push(&mut x, e)`, or a by-value argument of a generic function.
     For a generic function, the declared parameter is shaped as in a call,
     and the other arguments as in the pre-pass.
   - **The result:** a fully solved type acts as the `let`'s annotation.
     Anything else leaves the value to ask for its annotation, as before.
     Locals declared after the `let` are not shaped, so the inferred type
     never depends on code checked later.

Probes of section 4 were run with the release compiler on 2026-11-29.

Step 1 has no dependencies. Steps 2-4 build on it in order. FND-INFER-ARGS
is steps 1-4. Steps 1-4 change only the checker, so the evaluator, the MIR and
both backends see the same checked tree as today.

## 7. Decisions (user, 2026-11-29: every recommended option)

- **I1. Where the variables live.**
  - *Recommended:* a separate `IType` that lives for one call nest and is
    solved before interning (section 2). `Type`, layouts and every pass
    after the checker are unchanged.
  - *Alternative:* `Type::Var` inside the checked tree, solved at the end of
    each function and then substituted through the tree (Rust's approach).
    That would need deferred layouts, and every `Type` match in the checker
    would have to handle variables.
- **I2. Inference from a later statement.** `let mut v = Vec.new(); v.push(3);`
  is the usual pattern once FND-STD-MUT makes `push` a `&mut self` method.
  It needs the binding's type to come from a later statement.
  - *Recommended:* step 5. It uses I-LAMBDA-INFER's existing rule for
    `let f = fn(x) {..}`: the binding's **first use** fixes its variables,
    with the same bounded search and the same "annotate it" diagnostic. It is
    still local: one binding, one use, never a whole-function solve.
  - *Alternative:* stop at one statement, and keep requiring
    `let mut v: Vec<i64> = Vec.new();`.
- **I3. Literal defaulting.**
  - *Recommended:* literals are soft (section 2), so argument order stops
    mattering. This accepts more programs, and nothing that is accepted today
    changes type: a literal that today fixes `T = i64` still does when nothing
    else constrains it.
  - *Alternative:* keep today's first-come order.
