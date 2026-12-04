# Risp

## Compiler specification • Draft 0.9

The reference compiler targets Safe Rust. It takes a checked Risp module, lowers its ordinary core definitions to Rust, and associates the public Risp names with their emitted definitions. Compiler conformance concerns observable behavior on valid calls. Risp’s source typing and safety judgments are defined in the kernel. [Kernel §7](risp-kernel-spec.md#s7) · [Kernel §11](risp-kernel-spec.md#s11)

### Compiling a module

1. Apply the preparation rules to the complete source. Check every executable definition, build the staged exports if present, and validate the LF declarations against the resulting module. A successful preparation supplies `Ready(Q,Public)`. Report a preparation error or resource limit with its phase. [Interpreter §19](risp-interpreter-spec.md#s19) · [Kernel §23](risp-kernel-spec.md#s23)
2. Translate `Q` by §8, including any standard library definitions linked into the source. Give fresh Rust names to its resolved bindings. Preserve the public map and its source signatures for the host adapter. Private generated helpers can be emitted into the same crate. The host looks up functions by the Risp public map. [Standard library §24](risp-standard-library-spec.md#s24)
3. Compile the emitted source with a compatible Rust toolchain when a native artifact is requested. A target toolchain failure is a backend outcome. The source verdict comes from step 1. For the optional differential test in §9, the translator can also emit the Rust image of a structurally resolved example whose Risp checker rejected it.

**Observable result.** For a successfully compiled module, use the same valid, portable call request on each side. With sufficient resources, a terminating reference call must give the same encoded result in compiled execution. Conversely, every value returned by compiled execution must be a reference return on that request. A toolchain or resource limit gives an inconclusive comparison. For example, the `inc` in Kernel §23 maps to the following Rust item up to fresh names, using the prelude of §8. Its LF replay succeeds before emission. Invoking the public Risp name with `word(41)` must yield `Return(word(42))`. [Kernel §23](risp-kernel-spec.md#s23) · [Interpreter §19](risp-interpreter-spec.md#s19)

```rust
fn g0(x0: u32) -> u32 { add32(x0, 1u32) }
```

The verification record identifies the source safety theorems, the emitted Rust fragments with all-input translation proofs, and the executed native comparisons. [Verification record](verification.md) Rust 1.85.0 with edition 2024 is one reproducible baseline for those comparisons. [Rust 1.85.0 release](https://blog.rust-lang.org/2025/02/20/Rust-1.85.0/)

<a id="s8"></a>

### 8. Reference translation into Safe Rust

Write `⟦·⟧` for translation. Translate the resolved kernel forms directly. Each global, local, type parameter, lifetime, and lambda label receives a fresh valid Rust identifier from a disjoint prefix and its preorder binder number. Use the same identifier at every occurrence. Preserve source identifier spelling only in `symbol` and `quote`. An ASCII string literal can represent every permitted spelling. Generated implementation names are distinct from user names, even when a source name such as `match` is a Rust keyword.

Emit the following fixed safe prelude. Helpers receive operands by value, except where a borrowed argument is shown. Their argument types make operand checks and order explicit. The prelude is part of the translation and has no user-definable behavior.

```rust
#![forbid(unsafe_code)]
#[derive(Copy, Clone, PartialEq, Eq)]
struct Sym(&'static str);

enum Dat {
    Nil,
    Bool(bool),
    Num(u32),
    Sym(Sym),
    Cons(Box<Dat>, Box<Dat>),
}

fn make_cons(a: Dat, b: Dat) -> Dat { Dat::Cons(Box::new(a), Box::new(b)) }
fn add32(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
fn is_zero(a: u32) -> bool { a == 0 }
fn sym_eq(a: Sym, b: Sym) -> bool { a == b }
fn seen<T>(_: &T) {}
fn put<T>(p: &mut T, value: T) { std::mem::drop(std::mem::replace(p, value)); }
```

Map `Unit, Bool, U32, Symbol, Datum` to `(), bool, u32, Sym, Dat` respectively. Map `Pair A B` to `(⟦A⟧, ⟦B⟧)` and `Fn (A₁…Aₙ) B` to `fn(⟦A₁⟧,…,⟦Aₙ⟧) -> ⟦B⟧`. `(ref a D)` becomes `&'a ⟦D⟧`, and `(ref-mut a D)` becomes `&'a mut ⟦D⟧` with the fresh lifetime spelling substituted. An ordinary item becomes a private `fn` with the translated parameter and return types. Each `(shared r D)` translates to `r: &⟦D⟧` with its own elided input lifetime. Emit `mut` for precisely the marked bindings and generate generic parameters `T` or `T: Copy`. Type every local declaration using the source annotation. A `begin` introduces a Rust block. In expression positions the body expression remains the tail of a block. A Rust expression printer must parenthesize operands wherever necessary to preserve the target syntax tree.

| Lisp form | Rust template |
|---|---|
| `n`, `#t`, `#f`, `(unit)`, `(symbol s)` | A decimal `u32`-suffixed literal, `true`, `false`, `()`, `Sym("s")`. |
| `(quote d)` | Recursively emit the `Dat` constructors in [Kernel §2](risp-kernel-spec.md#s2), using `make_cons` for each cons. A quoted numerical leaf is `Dat::Num(nu32)`. |
| Place `x`, `(field p i)` | `x`, `(P).i` respectively, where capitalized operands in this table stand for translations. A value use emits the place itself. |
| `pair`, `cons`, `add`, `is-zero`, `symbol-equal` | `(A,B)`, `make_cons(A,B)`, `add32(A,B)`, `is_zero(A)`, `sym_eq(A,B)`. |
| `bool->datum`, `u32->datum`, `symbol->datum` | `Dat::Bool(E)`, `Dat::Num(E)`, `Dat::Sym(E)`. |
| Direct-call markers `share` and `reborrow` | `&P` and `&*r`, in the written argument position. |
| `if` / `begin` | `if C { T } else { F }` / `{ S… E }`, including one semicolon for each emitted statement. |
| Direct call / `fn-val` / `invoke` | A direct call produces `f::<Types…>(Args…)`. Coerce a function item to its translated pointer type for `fn-val`. Emit `(F)(Args…)` for `invoke`. Omit the turbofish where there are no type arguments. |
| `lambda` | Lift to its own private nongeneric item with the given signature. Its expression is the fresh item coerced to its corresponding `fn` type. |
| `let` / `let-mut` / `drop` | `let x: T = E;`, `let mut x: T = E;`, `std::mem::drop(E);`. |
| Direct borrow / borrow via `v` | `let r = &P;` or `let r = &mut P;`. A view call emits `let r = v(&P);` or `let r = v(&mut P);` according to its signature. |
| `load` / `touch` | `(*r)` / `seen(&*r);`. Reborrowing for `touch` ends at its call. |
| `assign-root` / `write-ref` | `x = E;` / `{ let tmp = E; put(&mut *r, tmp); }`, with a fresh `tmp`. Plain assignment at a root also supports partially moved storage. The source's intermediate destruction states are specified in [Kernel §7.1](risp-kernel-spec.md#s7-1). |
| `replace-place` | `{ let tmp = E; put(&mut P, tmp); }`. Generate a fresh `tmp`. This temporary preserves RHS-first order, including when it reads the destination. |

In a function-pointer coercion emit `{ let k: fn(…) -> … = item; k }`, with a fresh `k` and the signature taken from the declaration and explicit instantiation. The expected pointer type uses the declared payload types by value, including for a rejected `fn-val` on a borrowing declaration. Never synthesize a type or choose a temporary placement using the success or failure of the Lisp ownership checker.

A `match-datum` translates to `{ let tmp: Dat = E; match tmp { ARMS } }` with a fresh `tmp` and the five fixed enum patterns. The typed temporary moves a place scrutinee before Rust inspects its discriminant. For `Nil` bind nothing. For `Bool(x)`, `Num(x)` and `Sym(x)` bind the payload by value. For `Cons(h,t)` use two fresh pattern binders and emit the arm `{ let x: Dat = *h; let y: Dat = *t; Econs }`. Qualify each pattern with `Dat::`. Source ownership is transferred to `tmp` even when the selected arm ignores its payload. The abstract machine and helper prelude agree on how the children are owned. A `Dat` carries no user destructor. [Rust Reference, matching on places](https://doc.rust-lang.org/reference/expressions/match-expr.html)

For `match-ref r`, emit `{ let tmp: &Dat = &*r; match tmp { ARMS } }`. Match the same five variants. In a scalar arm bind the source owner to `*payload`, copying the scalar. In a cons arm bind each source child at type `&Dat` using `boxed.as_ref()` on the corresponding matched `&Box<Dat>`. Evaluate the translated arm in that scope. Rust's reference-pattern rules explain the target bindings. [Rust Reference, binding modes](https://doc.rust-lang.org/reference/patterns.html#binding-modes)

Each view becomes `fn v<'a>(r: &'a S) -> &'a T`, with `mut` on both references for a unique view. View locals translate to ordinary typed locals with their declared mutability. A return path based at the input starts with `(*r)`. A path based at a local starts with that local. Append each field selection. Emit `&PATH` or `&mut PATH` according to the declared output. This translation also exists for a rejected view, including a projection from a local. The target compiler diagnoses it independently.

<a id="s9"></a>

### 9. Differential testing against Safe Rust

For a particular test program `P ∈ D₀`, compare the verdict of a Lisp checker implementing [Kernel §§3–6](risp-kernel-spec.md#s3) with the result of compiling `Image(P)` from §8. Generate the image directly from resolved syntax, including when the Lisp checker rejects the example. Drafts 0.1 and 0.2 used the following reproducible configuration. The `+1.85.0` selector is provided by rustup.

```sh
rustc +1.85.0 --edition=2024 --target=x86_64-unknown-linux-gnu \
  --crate-name lisp_image --crate-type=lib --emit=metadata \
  -A warnings lisp_image.rs
```

Record the toolchain version, source verdict, and target result for each test. A type or borrow diagnostic counts as a rejection. A toolchain failure, timeout or resource limit yields an inconclusive test. On a disagreement, retain the source and emitted crate so the source rule, compiler and translation can be examined independently. Ground outputs of selected terminating examples can also be compared using [Kernel §7](risp-kernel-spec.md#s7)’s observation model. These are empirical checks of compatibility. The source proof in [Kernel §11](risp-kernel-spec.md#s11) uses only the Lisp rules. [Rust Reference, introduction](https://doc.rust-lang.org/reference/introduction.html) · [rustc command-line arguments](https://doc.rust-lang.org/rustc/command-line-arguments.html)

<a id="staged-comparisons"></a>

#### Optional Rust comparisons for staging

For differential testing, `W(P)` is a metadata-only Safe Rust crate for the written generators and all template bodies, including a discarded quotation. When the source build succeeds, `Image(Q)` is the separate Rust translation of the executable residual. Record a result for each comparison using §9.

**Construction of the compile-only crate.**

1. At the final level map data types using §8. At every earlier level use the §8 images of the four scalars. Map `Code(S̄ ⇒ T)` to the Rust function-pointer type `fn(Args) -> R`, where `R` is the next-level image of `T` and `Args` is the tuple of the next-level input images. Use `()` for zero inputs and `(A,)` for one, even when `A` is unit. This encoding is injective on types at a fixed phase and its build-level values are `Copy`.
2. Emit the checked prelude, all translated base items, and a typed stub for every export so that base code and templates can call its signature. A **stub** declares the indicated argument and result types and has the body `{ loop {} }`. It is compiled for metadata only. For every export separately emit a zero-argument build function with the stated tower result type and the translated generator as its body.
3. Translate build literals and primitives by their §8 images, `if` to Rust `if`, and `glet` to a block with a typed local and a tail expression. Translate a fold to a block that binds a fresh `count: u32` and the explicitly typed accumulator in that order. The Rust accumulator binding is mutable. Emit `for _ in 0u32..count { a = STEP; }` and return `a`. The step body is checked even for literal count zero.
4. A code literal uses the walk of [Kernel §15](risp-kernel-spec.md#s15) to partition its body and immediate producers **syntactically**. For each slot interface `(S̄) T` emit a fresh monomorphic stub with those ordinary separate positional arguments and result, using the type map of the target phase. Translate a slot application to a call to this stub. Independently emit a private function for the walked quotation body with its declared ordinary parameters and result. Apply this procedure recursively to nested quotations. Previously allocated slots retain their global identities, including inside a lifted §8 lambda.
5. At the construction site, emit a Rust block. For each immediate producer, insert `let _: fn(Args) -> R = PRODUCER;` using the **written splice interface**. Then return a marker of the code literal's own declared type. A lift similarly emits `let _: B = VALUE;` followed by a nullary marker of result `B`. A total marker expression for input tuple `A` and result `R` is `marker::<A,R>()` with the following safe definitions.

```rust
fn opaque<A, R>(_: A) -> R { loop {} }
fn marker<A, R>() -> fn(A) -> R { opaque::<A, R> }
```

The producer binding checks the correspondence between the earlier code type and the slot declaration. The stub call checks its arguments and all resulting ownership transfers. The private function checks the body of every code literal. All three are necessary. Template bodies can appear in an unused build branch, and a type in a producer can be wrong even when the slot call in isolation looks valid. Fresh names and all signatures in this construction come from syntax. The source typing verdict is never an input to the translation.

The two Rust images give different test observations. A discrepancy can identify a problem with the compatibility translation even when the language-level proof still applies.

Run `cargo build --offline -p risp-interpreter` followed by `python3 -B conformance/compare_rust.py` from the workspace root for the ordinary and staged metadata comparisons. `risp metadata FILE` prints the independent comparison image. `risp emit FILE NAME …` prepares the module and emits the executable wrapper. The comparison runner retains the source, emitted image and rustc diagnostics on a mismatch.
