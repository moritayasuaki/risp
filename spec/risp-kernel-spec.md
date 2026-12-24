# Risp

## Kernel language specification • Draft 0.9

Risp is a statically typed, staged Lisp with Rust-style ownership and borrowing. A complete source program uses explicit S-expressions and the type annotations required by the grammar. An optional `lf` block checks proofs written in a dependent function calculus against the checked program.

For a closed, well-typed call, each finite execution prefix respects initialization, ownership and live loans. A terminating call returns a value of its declared type. The paper proofs for ordinary and staged programs appear in §§11 and 16. Section 18 provides executable checks of selected proof steps. Section 23 specifies proof checking and its soundness argument.

The implementation extends the executable core with UTF-8 string literals and host operations. The extension defines its runtime types, effects and replay boundary separately. [Strings and host I/O](risp-host-io.md)

### The five Risp specifications

Section numbers are shared across the set so earlier citations still identify the same rules.

| Specification | Where to look |
|---|---|
| Kernel | Reading and typing a program (§§2–6), evaluating it (§7), safety (§11), staging (§§13–17), and LF proofs (§23). |
| [Standard library](risp-standard-library-spec.md#s24) | Public procedure signatures, source definitions, ownership and testable results (§24). |
| [Editor](risp-editor-spec.md#s21) | Inspecting and filling holes, delegating decisions, and tracing expansions through build and runtime (§§21–22). |
| [Interpreter](risp-interpreter-spec.md#s19) | Preparing a file, invoking a public name, reporting errors, and running the worked conformance cases (§§19–20). |
| [Compiler](risp-compiler-spec.md#s8) | Emitting Safe Rust, observing compiled results and running differential checks (§§8–9). |

<a id="s1"></a>

### 1. Two programs that the specification must distinguish

This function creates a shared borrow, reads through it, and then updates the owner. Blocks return their last expression. The function returns 3.

```lisp
(def last-use () () U32
  (begin
    (let-mut x U32 1)
    (borrow r shared x)
    (let n U32 (load r))
    (assign-root x 2)
    (add n x)))
```

The corresponding Rust function uses shortened identifiers for readability.

```rust
fn last_use() -> u32 {
    let mut x: u32 = 1;
    let r = &x;
    let n: u32 = *r;
    x = 2;
    add32(n, x)
}
```

Moving `(assign-root x 2)` above `(let n U32 (load r))` makes the program ill-typed. The type of `r` is identical in both versions. The later read keeps its loan live across the write in the second version. The comparison depends on the last use of `r` within its block. [The Rust Programming Language, §4.2](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html) · [Rust RFC 2094](https://rust-lang.github.io/rfcs/2094-nll.html)

| Feature in this draft | Design decision |
|---|---|
| Risp syntax and data | Parenthesized prefix calls, lexical variables, function values, `quote`, immutable cons cells, constructors for computed scalar payloads, and exhaustive consuming or borrowed case analysis. |
| Rust ownership | Implicit move or copy, partial moves of pairs, definite initialization, shared and exclusive loans, field disjointness, lifetime-parameterized projections, and call-scoped shared parameters. |
| Types and functions | Sized owned data, rank-one type parameters with an optional `Copy` bound, monomorphic function pointers, and noncapturing lambdas. Named ordinary functions support owned and shared parameters and mutual recursion. |
| Build-time generation | Typed code with explicit parameters, hygienic splicing, scalar lifting, and nested generation. Each emitted function is checked with the ownership rules of this core. |
| Boundary of the kernel | Capturing closures, arbitrary reference-valued expressions and aggregates, user traits or `Drop`, general macros, runtime `eval`, threads, and `unsafe` require further rules. Tail-call optimization is optional. |

<a id="s2"></a>

### 2. Reader and quotation

The reader maps a finite ASCII file to a sequence of trees. Whitespace consists of space, tab, CR, and LF. A semicolon starts a comment through the next LF or end of file. Tokens end at whitespace, a comment, a parenthesis, or end of file. Case matters. An identifier matches `[A-Za-z_][A-Za-z0-9_-]*` or is one of `bool->datum`, `u32->datum` and `symbol->datum`. A numeral matches `[0-9]+` and denotes an integer between 0 and 4294967295 inclusive. The other atomic tokens are `#t` and `#f`. Unrecognized tokens and unbalanced lists are reader errors.

An ASCII apostrophe, question mark or exclamation mark anywhere outside a comment gives `ReadError`. This rule applies before parsing a definition, `quote`, `symbol`, a code template or an LF block. For example, `(quote ready)` denotes a symbol, while `(quote ready?)` fails during reading. In a comment all three characters are ordinary text.

```text
d ::= identifier | numeral | #t | #f | (d*)
```

The reader preserves the nesting and atoms of each S-expression. The expression `(quote d)` builds a value of the **single sum type** `Datum`. A symbol in that tree undergoes no name lookup. Thus `1` has type `U32`, `(quote 1)` has type `Datum`, and `(quote (add x 1))` is a list of three elements, even when `x` is unbound. Evaluation builds a finite, structurally immutable value. Addresses and allocation identity are unobservable.

```text
q(identifier s) = Sym(s)                q(#t) = DBool(true)
q(numeral n)    = Num(n)                q(#f) = DBool(false)
q(())           = Nil                   q((d ds…)) = Cons(q(d), q((ds…)))
```

The reader accepts proper lists. The expression `(cons a b)` can also build an improper pair at run time. Lifetime names occupy a binder position and are written as plain identifiers, as in `(ref a U32)`. Sections 2, 4.1.2 and 7.1 of R7RS-small and Common Lisp `QUOTE` give precedents for literal data and the explicit `quote` form. Risp defines the `Datum` type and its ownership. [R7RS-small](https://standards.scheme.org/official/r7rs.pdf) · [Common Lisp HyperSpec, QUOTE](https://www.lispworks.com/documentation/HyperSpec/Body/s_quote.htm)

<a id="s3"></a>

### 3. Abstract syntax and the source domain

In the grammar, `*` and `+` are metanotation for repetition. `D*` is a sequence of data types, `i` is the token `0` or `1`, and `n` is any numeral. Metavariables `x` and `r` range over owner and reference binders respectively, `f` over ordinary definitions, `v` over view definitions, and `A` over type parameters. These sorts are resolved lexically.

```text
program ::= item*
item    ::= (def f (g*) (formal*) D e)
          | (view v (a) ((r R)) R vb)
g       ::= (A) | (A Copy)
formal  ::= param | (shared r D)
param   ::= (x D) | (mut x D)
actual  ::= e | (share p) | (reborrow r)
D       ::= Unit | Bool | U32 | Symbol | Datum | A
          | (Pair D D) | (Fn (D*) D)
R       ::= (ref a D) | (ref-mut a D)
vb      ::= (project z i*) | (let x D k vb) | (let-mut x D k vb)
k       ::= n | #t | #f | (unit) | (symbol s) | (quote d) | (pair k k)
p       ::= x | (field p i)

e       ::= p | n | #t | #f | (unit) | (symbol s) | (quote d)
          | (pair e e) | (cons e e) | (bool->datum e) | (u32->datum e) | (symbol->datum e)
          | (add e e) | (is-zero e) | (symbol-equal e e)
          | (if e e e) | (begin s₁ … sₙ e)
          | (f actual*) | ((inst f D+) actual*) | (fn-val f D*) | (invoke e e*)
          | (lambda (param*) D e) | (load r)
          | (match-datum e (nil e) (bool (x) e) (num (x) e)
                           (sym (x) e) (cons (x x) e))
          | (match-ref r (nil e) (bool (x) e) (num (x) e)
                         (sym (x) e) (cons (r r) e))
stmt    ::= (let x D e) | (let-mut x D e)
          | (borrow r m p) | (assign-root x e) | (replace-place p e) | (write-ref r e)
          | (touch r) | (drop e)
m       ::= shared | unique | (via v)
```

In `(begin s₁ … sₙ e)`, each `sᵢ` is a `stmt`, with `n ≥ 0`. In `(symbol s)`, `s` is a literal identifier. In `(project z i*)`, `z` is the view's reference parameter or an owned local in that view. Each literal field index selects one component of a binary pair, starting at zero. A bare `()` is data syntax inside quotation. The unit expression is `(unit)`.

**Structural domain D₀.** The following conditions define the parsed and resolved source programs to which the typing rules apply. They are decidable before move, loan, or expression type checking.

1. Definitions have distinct global names. Resolve globals before bodies. All literal keywords and type names in the productions, including `Copy`, are reserved in binding positions. Each may occur as a quoted symbol. The namespaces for globals, local terms, type parameters, and lifetimes are separate. Local bindings are sequential and lexical. An initializer sees the preceding scope. Within one parameter list, type parameter list, or case pattern, names are distinct. Other local shadowing uses fresh binder identities. A direct call head resolves to a global function. `invoke` calls a local function value.
2. All names resolve to the sorts specified by the grammar. Types are finite, well-scoped trees. A generic call or `fn-val` supplies exactly as many explicit type arguments as the callee declares. A bare direct call names a nongeneric function. An ordinary input is an owned formal or a call-scoped shared formal of a data type `D`. Results, stored values, lambda parameters and function-pointer interfaces use `D`. A reference binder is legal in the handle positions of `load`, `touch`, `write-ref`, `match-ref` and `reborrow`. A shared formal and each borrowed cons child introduce reference binders in the local term namespace. Resolve the nearest local first, then check its required sort. The two direct-call argument markers occur only in `actual` positions. Wrong modes for a syntactically valid actual, a unique handle supplied to `reborrow` or `match-ref`, and `fn-val` on a function with a shared formal are typing errors inside D₀. References in views follow the separate `vb` grammar.
3. Each view has one universally bound lifetime. Its input and output use that lifetime, the same reference mode, and ground data types (no free type parameters). A view's written result type need not agree with the selected field for membership in D₀. Each lambda is closed with respect to surrounding locals **and type parameters**. Its own parameters, locals, and resolved globals are available inside it. The host-language extension also supports closures over immutable owned values of ground type. Its capture, call and row rules are specified in [Strings and host I/O](risp-host-io.md#capturing-a-factory-argument).
4. In either `match-datum` or `match-ref` the five arms appear once each, in the order shown. Ordinary applications may still have the wrong **value** arity. Wrong operand types, insufficient `Copy` bounds, a projection through the wrong type, moves, loan conflicts, and returning a view-local address all remain in D₀. They are actual negative tests.

A reader error, an unresolved symbol in executable code, or storing a loan inside a cons cell is a front-end error outside D₀. Implementations distinguish that outcome from a failed typing derivation for a program in D₀. Domain membership can therefore be decided independently of acceptance.

**Kernel syntax.** Parsing and name resolution act directly on the productions in this section and §13. Risp defines no syntactic-sugar or macro-expansion phase. The conditional expression is `(if test consequent alternative)`. When the intended effect on one path is to do nothing, `(unit)` writes that outcome explicitly. For example, the following function returns zero when `reset` is true and returns its original input otherwise.

```lisp
(def reset-if () ((reset Bool) (mut n U32)) U32
  (begin
    (drop (if reset
              (begin (assign-root n 0) (unit))
              (unit)))
    n))
```

`when`, `and`, `or` and `persist` are ordinary identifier spellings. At the head of an ordinary direct call, they require a matching declared function and have the usual eager call semantics. Inside `quote` they denote symbols. In an earlier build phase, the expression forms allowed there are exactly those in §13.

**Operand order.** R7RS-small §4.1.3 leaves call operand order unspecified. Risp fixes left-to-right order because reading and moving an owner in different orders can change acceptance. [R7RS-small, §4.1](https://standards.scheme.org/official/r7rs.pdf) · [Rust Reference, expressions](https://doc.rust-lang.org/reference/expressions.html)

<a id="s4"></a>

### 4. Types, places, and typing judgments

The executable language also supports a unary control parameter `(Cont A R)` for explicit continuation-passing style. The checker tracks its resolved binder across normal branches and tail calls. The introduction form is `(cont ((x A)) R body)` and its consuming transfer is `(resume k value)`. In `(invoke f k)`, a function of type `(Fn ((Cont A R)) R)` takes ownership of the same `k`. Additional data arguments to `f` precede the continuation. [Typing, effects and examples](risp-host-io.md#linear-continuations)

The executable extension for [custom effect handlers](risp-host-io.md#custom-effect-handlers) accepts module declarations `(effect E (op (A ...) B) ...)`. The qualified operation token `E.op` joins two identifiers. The payload and reply types must be closed and may contain callbacks. Nested `Cont` types are excluded. A request `(perform E.op arg ...)` consumes the payloads and yields a reply of type `B`.

In `(handle body (E.op (x ... k) clause) ...)`, the body determines the answer type `T`. A direct `(resume k reply)` sends a `B` and yields the protected computation's answer `T`. For a non-tail resumption, the checker lifts the remaining code into a function `T → T` using ordinary closure rules. The internal transfer stays linear with type `Cont B B`. The dynamic handler stores the lifted function and applies it outside the group on successful completion, newest first. The body masks only handled operations. Both parts of reachable clauses contribute effects in the enclosing scope. [Proof boundary](verification.md#user-defined-effect-handlers)

`Σ` maps each global to its declared signature. `Δ` records type variables and their bounds. `Γ` maps each owner to its data type and its binding mutability. `H` maps each reference name to its mode, referent type, protecting loan identity, static footprint and target description (§5.1). A direct borrow uses its own identity. Several names can describe read-only descendants protected by that same loan. Types are equal by structural equality, with bound variables compared up to renaming. Ground symbols compare by their exact ASCII spelling. Ordinary type parameters are implicitly `Sized`.

The least predicate `CopyΔ` holds for `Unit`, `Bool`, `U32`, `Symbol`, every `Fn` type, an `A` declared with `Copy`, and a `Pair` whose two component types satisfy the predicate. `Datum` is affine. Even a variable holding `(quote ())` moves when evaluated by value. The copyability of function pointers is independent of their parameter and result types. Explicit type substitution is simultaneous and capture-avoiding. [Rust Reference, special types and traits](https://doc.rust-lang.org/reference/special-types-and-traits.html) · [Rust Reference, generic bounds](https://doc.rust-lang.org/reference/trait-bounds.html)

Write `Γ ⊢ p : D` for a **place**. A root looks up its binding in `Γ`. A projection requires its base to have type `(Pair D₀ D₁)` and returns `Dᵢ`. The place is mutable exactly when its root owner was declared mutable. Two paths **overlap** when they have the same binder identity and one's index sequence is a prefix of the other's. In particular, `p.0` and `p.1` are disjoint, and `p` overlaps both. Static paths describe ownership at a program point. They have no relation to equality of stored values. [Rust Reference, place expressions and moves](https://doc.rust-lang.org/reference/expressions.html#place-expressions-and-value-expressions) · [Rustonomicon, Splitting Borrows](https://doc.rust-lang.org/nomicon/borrow-splitting.html)

Write `Σ; Δ; Γ; H ⊢ e : D` for the structural type judgment. Sections 5–6 add the flow and view premises. CFG denotes the control-flow graph. An item is well typed when its result checks against its declaration and every reachable **syntactic CFG node** satisfies the flow rules. Both successors of a conditional count, including one under a literal guard. The global judgment `⊢L P` checks every definition and every lambda body, including unused ones. The following rules apply directly to resolved kernel expressions.

| Expression | Premises and result |
|---|---|
| `n`, booleans, `(unit)`, `(symbol s)`, `(quote d)` | Yield `U32`, `Bool`, `Unit`, `Symbol`, `Datum` respectively. |
| Owner place `p` in value position | Yield its place type. Emit a read for a `Copy` type and a move otherwise. |
| `(pair a b)` / `(cons a b)` | The first yields `Pair A B` from operands of types `A,B`. The second takes two `Datum` values and yields `Datum`. |
| `bool->datum`, `u32->datum`, `symbol->datum` | Evaluate one expression of type `Bool`, `U32` or `Symbol` respectively. Construct `DBool`, `Num` or `Sym` from its value and yield an owned `Datum`. Its outer node has a fresh ownership token. |
| `add`, `is-zero`, `symbol-equal` | Signatures are `(U32,U32) → U32`, `U32 → Bool`, and `(Symbol,Symbol) → Bool`. Addition wraps modulo 2³². |
| `(if c t f)` | `c : Bool` and `t : D` and `f : D` give result `D`. Both arms begin in the same incoming scope. |
| `(begin s… e)` | Check statements in order in a fresh scope, then check `e`. Its type is the result. Remove the scope's binders on exit. |
| Direct or instantiated call | Substitute the supplied types in the signature. Each actual type for a `Copy` parameter must satisfy `CopyΔ`. Check actuals against the corresponding parameter modes and substituted types, in order and at the declared arity, using §5.1. Return the substituted result type. |
| `fn-val`, `lambda`, `invoke` | `fn-val` requires an all-owned signature, checks its instantiation bounds and yields the corresponding `Fn`. A lambda checks its body against its stated result in its own parameter scope and yields that `Fn`. `invoke` first requires a callee of type `(Fn (D₁ … Dₙ) D)`, then checks its arguments and returns `D`. |
| `(load r)` | For a handle `r` of referent type `D` require `CopyΔ(D)` and yield `D`. Record a use of `r`. An affine value cannot be moved out through a reference. |
| `match-datum` | Consume a `Datum` scrutinee by value. Check every arm against the same result type. The nil arm binds no values. The remaining arms bind immutable payloads of types `Bool`, `U32`, `Symbol`, and `Datum × Datum` (two distinct binders), respectively. |

A `match-ref` requires a shared handle to `Datum`. Each arm has the same result type `D`. Its scalar binders are immutable owners of copied `Bool`, `U32` or `Symbol` payloads. Its cons binders are shared handles to the existing two `Datum` children in the selected arm. Section 5.1 gives their footprints and scope.

A definition's body is checked once with abstract type variables and its declared bounds. For example `(def twice ((T Copy)) ((x T)) (Pair T T) (pair x x))` checks. Removing `Copy` makes the second occurrence of `x` a use after move, even if every call site supplies `U32`.

<a id="s5"></a>

### 5. Control flow, initialization, and loans

**Event graph.** Build a finite acyclic control-flow graph for each ordinary function or lambda. Use a separate graph for every body, including a recursive function. A call site has one normal continuation in its caller. Literals and function pointers produce no owner event. Value occurrences of places, reference operations, bindings, and assignments produce the events below. Concatenate operand graphs left to right, evaluating the callee of `invoke` first. Assignment evaluates its right-hand expression before it accesses the destination. Branches fork after their test or scrutinee and join after the selected arm's result has been obtained and its bindings have left scope. An owned operand waiting in a temporary contains no references and has no source-level place name. A pending direct call can additionally hold the pinned shared descriptors of §5.1. [Rust Reference, assignment evaluation](https://doc.rust-lang.org/reference/expressions/operator-expr.html#assignment-expressions)

**Initialization.** Define `Leaves(p,D)` by recursively splitting pairs. All other data types, including an abstract `A`, contribute the one leaf `p`. Maintain a set `I` of definitely initialized leaves. Owned parameters start with all their leaves. Shared parameters occupy the handle environment. At a join take the intersection of predecessor sets, projected to in-scope owners. Remove a scope's leaves on exit. A whole value is available exactly when all its leaves are in `I`. Moving one field preserves the other field. The runtime may still owe destruction of a field initialized on only one path. `I` is a *must* analysis and never instructs the runtime to skip that destruction.

**Loan liveness.** Give each `borrow` statement a distinct static reference identity, including unused ones. Each directly issued loan has one static footprint. Section 5.1 defines the additional loan identities for calls and relates borrowed pattern names to their protecting identities. Between creation and last use the binding is immutable, cannot be copied into another binding, and cannot be reassigned. A `via` call produces one caller-side loan on its **entire actual input path**. Thus local-reference liveness on this domain reduces to the following equations over sets of binder identities.

```text
Out(n) = union { In(s) | s is a successor of n }
In(n)  = Use(n) ∪ (Out(n) ∖ Def(n))
```

Use the least solution, with empty sets at function exit. Handle uses record their protecting identities. A `load`, `touch` or `write-ref` destination uses the identity of its operand. A borrow defines its own fresh identity. Section 5.1 lists the uses and definitions for calls, borrowed matches and function entry. All other use and definition sets are empty. At scope exit its local reference names disappear. Lexical resolution prevents any successor outside the scope from using them. A loan is active before event `n` exactly when its identity belongs to `In(n)`. Borrow creation checks other active loans even if its new binder has no use. Its own loan is live at creation's output only if a successor needs it. Thus an unused second borrow can still conflict with a live first one. Liveness on an outgoing edge is the incoming set of its successor. The union before a fork accounts for either continuation. The compiler guide describes Rust's general analysis on MIR. This smaller system uses the restrictions on references in §3. [Rust Compiler Development Guide, MIR borrow check](https://rustc-dev-guide.rust-lang.org/borrow-check.html) · [Rust RFC 2094](https://rust-lang.github.io/rfcs/2094-nll.html)

**Permission check.** Given an owner path `p` and a mode `k`, filter the live loans to those overlapping `p`. A read or shared borrow requires every such loan to be shared. A write, move, drop of owner storage, or unique borrow requires that the filtered set be empty. For `load` and `touch`, check shared access. For `write-ref`, check write access. A use through `r` is authorized by `r`'s own loan. Omit the protecting identity of that handle when checking its access to the target. Check all other live loans in the ordinary way. A `touch` requires a valid reference and counts as a use. Touching a handle leaves its target in the same initialization state.

| Event | Static transfer, in addition to the permission check |
|---|---|
| `let` or `let-mut`, pattern binder | Check the initializer against the annotation where applicable, then add all leaves of the new owner to `I`. Patterns initialize their fresh owners on that arm only. |
| Evaluate owner place by value | Require `Leaves(p,D) ⊆ I`. For `CopyΔ(D)`, record a read. For an affine type, move the value and subtract its leaves from `I`. |
| `(borrow r shared p)` / `(borrow r unique p)` | Require initialized `p : D`. Unique additionally requires a mutable owner. Extend `H` with the mode, type, fresh identity, footprint `p` and target `p`. Creation checks the corresponding borrow access. |
| `(borrow r (via v) p)` | Instantiate `v`'s lifetime with this call loan. Require that `p` has the declared input referent type and is initialized. Use the declared input mode, including the mutability condition. Bind `r` with the declared output referent type and mode, but retain `p` as its static footprint. The caller consults the signature only. |
| `(assign-root x e)` | Evaluate `e` of exactly `Γ(x).type`, then require a mutable root `x` and write access. Add all of `x`'s leaves, even if the old value was partially or wholly moved. |
| `(replace-place p e)` | Evaluate `e` of the place type, then require an initialized mutable `p` and a replace-through-exclusive-borrow access. `replace-place` can update a field. It always requires existing storage containing a value. |
| `(write-ref r e)` | Evaluate `e : D`, where `D` is the referent type. At the write event require a live unique `r`. Replacement keeps the referent initialized. |
| `(drop e)` and scope exit | Evaluate `e` by value and destroy the result. At exit, after detaching the result, destroy departing owners in reverse binding order and visit only their initialized parts. Destroying owner storage requires exclusive permission. Reference bindings have a trivial destructor. |

The value-context rules can be written as inference rules. Here `D = typeΓ(p)`, `F = Leaves(p,D)`, `L = In(n)`, and `allowed` is the permission check above. The output is the type and the outgoing set of initialized leaves.

```text
F ⊆ I     CopyΔ(D)       allowed(L, read, p)
─────────────────────────────────────────────    COPY
Γ,Δ,L ⊢ ⟨p,I⟩ ⇒ ⟨D,I⟩

F ⊆ I     ¬CopyΔ(D)      allowed(L, move, p)
─────────────────────────────────────────────    MOVE
Γ,Δ,L ⊢ ⟨p,I⟩ ⇒ ⟨D,I ∖ F⟩
```

Direct owner access is possible again immediately after the last reference use on that execution path. Function-local owners cannot escape by reference through an ordinary `D` result. The separate rule for returning a borrowed value is in §6. [Rust Reference, destructors and drop scopes](https://doc.rust-lang.org/reference/destructors.html) · [Rust By Example, partial moves](https://doc.rust-lang.org/rust-by-example/scope/move/partial_move.html)

<a id="s5-1"></a>

#### 5.1 Shared arguments and borrowed datum patterns

In a declared signature write `own D` for either kind of owned binding and `shr D` for a shared parameter. The `mut` marker on an owned parameter governs the new local binding. A shared parameter is universally quantified over its input lifetime, independently for each such parameter. Its lifetime spans this invocation. The type of an ordinary result is an owned `D`. An argument descriptor is internal to a direct call. It cannot be stored in an owner, returned, passed to `invoke`, or put into generated code.

For each handle `r`, write `g(r)` for its protecting loan, `F(r)` for the conservative static footprint, and `addr(r)` for its dynamic target. Direct and via borrows supply the loan and footprint from §5. For each shared formal allocate a distinct symbolic external root `ext(r)` for checking its body and set `F(r)=ext(r)`. The dynamic binding records the caller’s descriptor. Two external footprints may overlap each other. All external footprints are disjoint from the callee’s fresh owned roots. All accesses through external footprints are shared. An owner place `p` can start only at an owned binder. This prevents a callee from using a symbolic external root as a writable place.

A direct call first substitutes type arguments and checks arity. The judgment for one actual against a substituted formal is given below. `I` is the current definite-initialization set. For an owned formal, evaluation can change `I`. Forming either kind of descriptor preserves `I`. A marker in an owned position or an ordinary expression in a shared position fails the mode check.

| Formal and actual | Static premises and emitted events | Prepared operand |
|---|---|---|
| `own D` and `e` | Check `e : D` using the ordinary expression rules, including its moves. | Detached value of type `D`. |
| `shr D` and `(share p)` | At this argument position require `p : D`, all its leaves initialized, and permission for a shared borrow. Issue fresh synthetic loan `g` on `p`. | Shared descriptor with target `p`, protected by `g`. |
| `shr D` and `(reborrow r)` | Require `r` shared with referent `D`. Read through `g(r)` at this argument position. | Existing address and protecting identity. |

`reborrow` forwards an already shared capability. An exclusive handle can be used with `load`, `write-ref` and `touch` under §5. This core gives it no coercion to a shared call argument. Distinct shared arguments may designate the same object.

Emit the actuals’ graphs left to right, then one dispatch node `n`. Let `Pins(n)` be the set of protecting identities of the prepared shared operands, collapsing duplicates. Set `Use(n)=Pins(n)` and `Def(n)=∅`. This makes an early argument’s loan live across every later argument, even if the callee ignores that formal. While the callee runs, suspend the caller with its continuation live set and all of `Pins(n)`. Release that call’s pins only upon return, including completion of callee cleanup. An already named loan needed by the continuation stays live there. A synthetic loan created for `share` ends at this return. The callee starts with fresh formal identities backed by the supplied descriptors. Calls through `Fn` have an empty pin set.

In `match-ref r` require a shared handle to `Datum`. The tag event uses `g(r)` and checks shared-read permission. The cons arm has two fresh names `h,t` with the same shared mode, `Datum` referent, footprint and protecting identity as `r`. Their dynamic targets append `hd` and `tl` respectively after testing the cons tag. The scalar arms introduce owned, copied payloads. The nil arm introduces no names. At arm exit discard the introduced binders. A later use of a child contributes a use of its original protecting identity. A write to the original owner between the tag test and that use therefore conflicts. In an arm with no later handle use the loan can end immediately after the tag test. Nested matches and recursive calls use the same rules.

The following inference rule gives the borrowed case independently of any representation of a cons cell. Write `J(Γ,H,e,T)` for the structural judgment of §4 with a fixed `Σ,Δ`. Write `child(r,k)` for a shared `Datum` descriptor with guard and footprint inherited from `r` and an appended selector `k`. The two child descriptors are introduced together only on the cons edge.

```text
H(r).mode = shared        H(r).referent = Datum
J(Γ,H,e_nil,T)            J(Γ[b:Bool],H,e_bool,T)
J(Γ[n:U32],H,e_num,T)     J(Γ[s:Symbol],H,e_sym,T)
J(Γ,H[h↦child(r,hd), t↦child(r,tl)],e_cons,T)
───────────────────────────────────────────────────────── MATCH-SHARED
J(Γ,H,match-ref r {nil↦e_nil, bool b↦e_bool, num n↦e_num, sym s↦e_sym, cons h t↦e_cons},T)
```

The three scalar extensions are immutable owned bindings. At the tag node the outgoing definite-initialization set equals the incoming set. Each scalar arm adds its one fresh payload leaf at entry. A cons arm adds no owned leaf. Strip each arm’s pattern binders at exit and intersect the five outgoing initialization sets. Each branch contributes its guard uses to the backward liveness union.

For direct-call checking write `args((a₁,…,aₖ),(M₁,…,Mₖ))=(G,P)` when the three actual rules above produce the sequential graph `G` and the set `P` of shared protecting identities. The empty sequence gives an empty graph and set. Appending an actual concatenates its graph and unions its singleton or empty protecting set. If `Σ(f)[θ]=(M₁,…,Mₖ)→D` and `θ` satisfies its written bounds, then the expression has type `D` with graph `G ; dispatch(P)`. All permissions and initialization premises are verified over this *whole* graph, so a later actual can keep an earlier loan live.

| Graph node | `Use` | `Def` |
|---|---|---|
| Function entry for shared formals | ∅ | Their fresh formal identities |
| Direct, via, or synthetic shared argument issuance | ∅ | The new loan identity |
| Load, touch, write through a handle, borrowed tag, shared forwarding | The protecting identity | ∅ |
| Dispatch | `Pins(n)` | ∅ |
| Introduce a borrowed cons child, leave an arm, return | ∅ | ∅ |

The checker can compute each protecting identity by lexical traversal before solving the graph. Define the graph compositionally by inserting events at the following boundaries. A sequence connects each normal exit to the next entry. A fork connects its discriminator to both arms of `if` or all five arms of a match and connects their scope-exit nodes to a single join.

| Source form | Event order |
|---|---|
| Literal, quotation, code label or lambda value | One value-production node. Check a lambda body in a separate graph. |
| Place as an expression | One copy or move event at the typed place. |
| Primitive, pair, cons or scalar-to-datum constructor | Operand graphs in written order, then a result-construction node. |
| `if`, consuming or borrowed match | Discriminator, fork, selected arm with its own binder entry and exit, join. The static graph includes every arm. A consuming match evaluates its scrutinee by value before its tag event. |
| `begin`, binding, explicit drop | Sequence statements and result, then leave the block. A binding evaluates its initializer before installing its owner. A drop evaluates its operand before destroying the detached result. |
| `assign-root`, `replace-place`, `write-ref` | Right-hand expression, one destination access and exchange, then the continuation. Cleanup belongs to the exchange’s outgoing edge (§7.1). |
| Borrow, load or touch | One event at the resolved operand. A via borrow uses the declared view’s footprint at that event. |
| Ordinary call, `invoke` or generated slot call | For `invoke` evaluate the callee first. Prepare actuals in order, dispatch, resume at the sole caller continuation. Each call has its own dynamic activation. |

Entry defines the parameters and exit detaches the result before dropping owned locals and parameters. Dataflow runs over this finite per-body graph. Evaluation runs over a stack of activations of those graphs. This distinction allows mutually recursive calls and finite intraprocedural checking. [Rust Book, references and borrowing](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html)

<a id="s6"></a>

### 6. Lifetime-parameterized views

A view projects a reference from its input. Its written signature is a restricted form of `∀a. Refₘ(a,S) → Refₘ(a,T)`. The input origin and the signature determine which owner protects the returned place.

```lisp
(view first-ref (a) ((r (ref a (Pair U32 U32)))) (ref a U32)
  (project r 0))
```

For a view body, introduce an origin `input(a)` for `*r`, and a fresh `local(x)` for each local initializer. Check each constant initializer at its annotated data type. The path judgment returns a referent type, an origin and a mutability flag. A place rooted at `r` starts at the *referent*, with the input mode. A place rooted at `x` starts at the local owner, with that owner's mutability. Induct down the field indices by the pair rule, preserving origin and mutability. The return rule is

```text
target(z, indices) = (T, origin, writable)
T = declared output referent type
origin = input(a)
output mode = unique implies writable
────────────────────────────────────────────────────    VIEW-RETURN
(project z indices) checks at the declared output R
```

A target rooted at a local fails the origin premise, including a local initialized with a constant. At the Rust target, the projection is a propagated address of an existing place. Borrowing a named local produces a reference into the function's frame. On a call, the **dynamic address** is the actual target extended by the projection. The **static footprint in the caller** is the input place of the signature. In the example, `(borrow l (via first-ref) p)` retains a loan on `p` for as long as `l` is needed. The direct borrow `(borrow l shared (field p 0))` retains a loan only on `p.0`. Section 10 gives both programs.

For the lifetime in a view signature, the caller must keep the input place valid for the whole region of uses of the result. Scope and liveness enforce this fact at local call sites. The fresh universally quantified input lifetime is independent of each view-local lifetime. Every owned data type `D` is lifetime-closed. Views carry the explicit interface lifetime `R`, and ordinary shared formals carry the implicit input lifetimes of §5.1. General variance (in particular the invariance of `&mut T` in `T`) becomes observable once nested reference types are admitted and requires an extension of these rules. [Rust Reference, subtyping and variance](https://doc.rust-lang.org/reference/subtyping.html) · [The Rust Programming Language, lifetime syntax](https://doc.rust-lang.org/book/ch10-03-lifetime-syntax.html)

<a id="s7"></a>

### 7. Dynamic semantics

Define call by value on a store of fresh owner locations. Each location holds a type-shaped value tree. Leaves may be uninitialized. A dynamic place is a location with a path of pair indices. An address reached through a shared datum handle can additionally contain the selectors `hd` and `tl`, checked against a cons tag at each such step. Reference bindings carry a mode and a dynamic place. Locations are natural numbers. A fresh allocation can take the next value of a monotone counter. The store is unbounded and arithmetic is total. Allocation exhaustion, stack exhaustion, elapsed time, and destructor traces are outside the observation model.

A big-step judgment `Σ; E ⊢ ⟨S,e⟩ ⇓ ⟨S′,w⟩` means that expression `e` under the lexical environment `E` terminates with value `w` and store `S′`. Take the least relation generated by the following clauses. Type derivations supply the copy or move annotation of each place use. A missing transition due to a hole or a dead location is stuck. Divergence is defined by the fuel construction below.

1. Values are unit, booleans, numbers modulo 2³², immutable symbol spellings, finite `Datum` trees, owned binary pairs, and function values consisting of a code label with any type instantiation. `quote` produces `q(d)`. A function pointer or lambda evaluates to its code label. A primitive evaluates its operands in order. `cons` forms a `Cons` node, `add` adds modulo 2³², `is-zero` tests equality to zero, and `symbol-equal` compares spellings. `pair` forms an owned product. Each scalar-to-datum constructor evaluates its operand once, checks the scalar tag, and allocates the corresponding tagged datum node.
2. A value use of `p` resolves its path and reads all initialized leaves. At type `D`, copy them when `CopyΔ(D)` holds in the checked body, otherwise replace its source leaves by holes and return that subtree. A generic function checked under an unbounded `T` may thus impose a logical move even for a `Copy` instantiation. A well-typed use of the original then requires reinitialization. Type arguments are carried to interpret structural operations. No physical erasure of the old bytes is observable.
3. A binding installs its initializer in a fresh location. `assign-root` writes its root after evaluating the right-hand side. In one step install the new tree and transfer the old partial tree to private cleanup work. `replace-place` exchanges an initialized place. `write-ref` exchanges the complete referent through the unique handle. Section 7.1 specifies the state before, during and after cleanup. A reference creation stores an address in the environment. `load` copies the initialized target, `touch` yields unit, and neither consumes the owner. A view call runs its constant initializers in a fresh frame, obtains its projected address, then disposes of its frame. The returned address points into the argument.
4. A block executes its statements in order, evaluates its final expression into a detached value, and disposes of its local bindings. `if` evaluates its boolean guard and exactly one branch. `match-datum` evaluates its scrutinee once and selects the tag. It binds the unwrapped payloads, transferring ownership of both children in the cons arm. A borrowed `match-ref` reads the tag once, copies a scalar payload or binds shared child descriptors, and leaves the original tree and all of its tokens in place. Only the selected arm runs. On arm exit it disposes of remaining arm bindings. Disposing of a pair or cons recursively destroys its present children in index order. Disposing of a reference releases the handle. A hole requires no action.
5. A direct call evaluates arguments left to right. `invoke` evaluates the function value first. Bind evaluated owned arguments to fresh roots in declared order. Bind shared formals to the prepared descriptors, keeping their backing loans valid in suspended callers as specified in §§5.1 and 7.1. Execute the body, detach the result, then dispose of the frame. Reuse this rule for recursive and mutually recursive calls. Each call has fresh locations even if it reuses the same static binder. Lexical variables are represented by their binder identities. Each function or lifted lambda starts with a fresh dynamic environment.
6. Observe a closed call at a type built from Unit, Bool, U32, Symbol, Datum and Pair. Compare its unit, booleans, words, spellings, tags and components structurally. Higher-order results can be tested by a closing typed context that applies them and returns such a value. To define an execution bound suitable for Agda or Lean, give every recursive evaluator invocation fuel `k`, recurse with `k−1` in every premise, and return `timeout` for `k=0`. For LF replay, §7.2 fixes the charged nodes and their children. Fuel bounds derivation height. For a well-typed call, termination means some bound yields a value. Divergence means every bound yields `timeout`. An attempted invalid operation yields a distinct fault. Section 11 proves that a well-typed closed call cannot produce one.

For example, the big-step clause for a true conditional composes the store produced by the guard with the selected arm. The rule for a false guard evaluates the third operand in the same way. Together they leave an unselected arm's moves unexecuted.

```text
Σ;E ⊢ ⟨S,c⟩ ⇓ ⟨S₁,true⟩     Σ;E ⊢ ⟨S₁,t⟩ ⇓ ⟨S₂,v⟩
──────────────────────────────────────────────────────    IF-TRUE
Σ;E ⊢ ⟨S,(if c t f)⟩ ⇓ ⟨S₂,v⟩
```

#### Runtime faults and finite prefixes

The abstract evaluator consumes resolved clauses and their copy/move annotations. At a step, it evaluates the actual tag, path, location, initialization bits and reference mode required by the clause. An unknown function label, wrong constructor or arity, invalid projection, dead location, read, move or borrow of an uninitialized place, or write through a shared handle yields `fault(reason)`. A write checks the destination after the right-hand side has been evaluated. A whole-root assignment and destruction may visit holes. They skip the missing parts. Retiring an already retired owned resource is a fault in the ownership accounting of §11.

A finite execution prefix may stop inside an operand, a call, or a destructor. To expose such prefixes, suspend a §7 clause before its next premise, recording the returned operands, remaining premises, lexical scope, and its destination for the result. On a subcall push a fresh activation with the caller's return point. On a value, resume the awaiting premise or finish at the top level. Pure constructors, store and loan events, and the selection of an arm are elementary transitions. Section 7.1 specifies the elementary exchanges and cleanup steps used for finite-prefix claims. This is the evaluation order of the clauses above. The finite-fuel presentation stops with `timeout` when a premise has zero fuel. A timeout and a fault are distinct outcomes. Permission violations are properties of the access trace defined in §11, which is sufficient even for an evaluator that represents loans only as addresses.

<a id="s7-1"></a>

#### 7.1 Exchange, cleanup, and suspended calls

A running configuration records the current graph node, activation and environment, a stack of pending continuations, an operand stack, the store `S` and a fresh-location counter. A pending operand is either an owned value of the corresponding expression type or a shared descriptor in a marked direct-call position. The detailed control states used here are `At(n)`, `Clean(W,K)` and `Final(v)`. `K` includes the suspended activations, their environments, typed operands already produced, next instruction and call pins. An evaluation context consumes its operands in the §5.1 order. The value in a completed context fills exactly the next operand or the caller’s result slot. Branches evaluate only the selected successor.

For an owned address `a`, `S[a]` is a whole or partial subtree. A missing part is `hole`. Only an owned pair may have separately moved fields. For a handle, evaluate its recorded address, checking each pair or cons selector. A dead root, bad selector, mode error or forbidden hole produces the §7 fault appropriate to the operation. A successful destination check and the following transfer are one elementary exchange. The right-hand operand has already been evaluated into a detached value `v`. Here `K` is the continuation after the write, with `v` removed from the operand stack.

```text
EXCHANGE   (S, Write(a,v), K)  →  (S[a := v], Clean([old], K))
           where old = S[a] in the input store

CLEAN-END  (S, Clean([], K))   →  (S, resume K)
CLEAN-HOLE (S, Clean(hole :: W, K)) → (S, Clean(W,K))
CLEAN-PAIR (S, Clean(Pair(l,r) :: W, K)) → (S, Clean(l :: r :: W,K))
CLEAN-CONS (S, Clean(Consᵘ(l,r) :: W, K)) → (S, Clean(l :: r :: W,K))
           retire token u in this step
CLEAN-ATOM (S, Clean(Atomᵘ :: W,K)) → (S, Clean(W,K))
           retire token u of Nil, DBool, Num or Sym when this is a Datum
CLEAN-COPY (S, Clean(b :: W,K)) → (S, Clean(W,K))
           for a unit, boolean, word, symbol or function pointer value
```

The left child precedes the right in the worklist. A previously retired token faults. `assign-root` requires a mutable root and accepts a partial or absent old value. `replace-place` and `write-ref` require a complete old value, with a mutable place or unique handle respectively. Each requires its §5 permissions. At every cleanup step the store already contains the new value. The outgoing initialization and loan state of the exchange therefore applies throughout `Clean`. Work owns the detached old subtree. Its tokens are unavailable to source expressions. Cleanup runs to completion before the next source instruction. A physical implementation can reclaim memory differently whenever it implements the same source behavior. [Rust standard library, mem::replace](https://doc.rust-lang.org/std/mem/fn.replace.html)

For explicit drop, take the value from the operand stack into `Clean([v],K)`. At a block, match arm or function exit first detach the result into `K`. As one scope-exit step remove its departing environments and owner roots, collect their actual partial contents in reverse binding order, and start `Clean(W,K)`. Check the exit permissions before removal. Discard handle descriptors without adding any datum token. The saved continuation holds the post-exit typing and initialization state. On function return release the caller’s pins after the callee cleanup. Thus an intermediate cleanup state never combines pre-exit scope obligations with roots already removed.

Dispatch converts each prepared owned operand into a fresh parameter root and each shared operand into a formal descriptor. Push the caller’s continuation together with its pins. Existing roots persist. If an external formal is forwarded again, following the chain of backing descriptors reaches an older live activation or a host input root. The call stack is finite at every finite prefix. A borrowed tag test reads `S[addr(r)]`. For a cons, create the two shared child descriptors in the chosen arm. The store and ownership tokens are identical immediately before and after this tag step. `match-datum` consumes its detached tagged value and retires its outer token before transferring any payloads.

<a id="s7-2"></a>

#### 7.2 Canonical derivation height for LF replay

This section specifies the derivation height used by `(by-run f n k)` in Kernel §§7 and 23 and Interpreter §19. A checker must give the same proof verdict when it changes its stack representation, inlines a call, batches cleanup or traverses blocks differently. The measured tree is the evaluation of the checked residual core before such implementation transformations.

##### The judgment

Let `Evalₖ(Q,S,E,a)` evaluate a charged node `a` of the checked residual module `Q` in the store and environment specified by the core semantics. A successful outcome carries the resulting state and the appropriate value, completed statement, prepared shared operand or view address. A charged node at fuel zero yields `timeout` before performing any of its operations. At fuel `k+1`, execute its ordinary semantic rule. Evaluate each child named below with fuel `k`. Thread the store, environments, operands and continuations from one child to the next in their specified order. Stop at the first timeout or fault. Every sibling starts with the same numerical fuel. The effects of completed siblings are visible to later siblings.

Equivalently, for a finite successful evaluation tree `D`, its minimum successful fuel is

```text
h(D) = 1 + max({h(d) | d is a charged immediate child of D} ∪ {0}).
```

This height depends on the actual branch selections, call targets and arguments. Static checking still visits every required branch. An empty child list gives height one. The height of a list of siblings is computed by the maximum regardless of the list’s length. No implicit sequence constructor, argument-list spine, closing parenthesis or function-definition node contributes height.

##### Charged children

Each row defines one charged node. Evaluate only the children shown. Apply all the value, permission, state and ordering rules of Kernel §§4–7.1 at the same semantic points as in the ordinary evaluator.

| Node | Immediate charged children in order |
|---|---|
| A numeral, boolean, `(unit)`, `(symbol s)`, `(quote d)`, owner place in value position, `(load r)`, `(fn-val f …)`, or lambda expression | None. Read, copy or move a place as required. The whole field path is part of the place. A lambda produces its code label here. |
| `pair`, `cons`, `add`, `is-zero`, `symbol-equal`, `bool->datum`, `u32->datum`, `symbol->datum` | Each expression operand in written order. |
| `if` | The guard, then the selected arm. |
| `begin` | Each statement, then the result expression. Each statement is a sibling of the next statement and of the result. An empty statement sequence still has its result child. |
| A direct call, including `((inst f …) …)` | The actuals in source order, then the body of the resolved callee. An owned actual is its ordinary expression node. A `(share p)` or `(reborrow r)` actual is a leaf with height one. The pinning and dispatch rules apply. |
| `invoke` | The function-valued expression, the argument expressions, then the body denoted by the obtained label and instantiation. The selected body is a child of this `invoke` node. |
| `match-datum` | The scrutinee expression, then the selected arm body after setting up its binders. |
| `match-ref` | The selected arm body after reading the tag through the handle and setting up its binders. The handle in this form is a binder reference. |
| `let`, `let-mut`, `assign-root`, `replace-place`, `write-ref`, or `drop` statement | Its initializer, right-hand side or dropped expression, respectively. Evaluate it before modifying the destination or starting explicit destruction. |
| `(touch r)`, `(borrow r shared p)`, or `(borrow r unique p)` statement | None. |
| `(borrow r (via v) p)` statement | The body of the resolved view in its fresh view environment. Addressing the actual place and giving the view its input descriptor are administrative operations. |
| View body `(project z i…)` | None, including for multiple field indices. |
| View body `(let x D c vb)` or `(let-mut x D c vb)` | The constant initializer `c`, then the rest of the view body `vb` in the extended environment. View constants use the ordinary literal or `pair` rows above. These view forms are nested by the view grammar. |

Binder installation, generic substitution, place or handle resolution, fresh-name and token allocation, literal-datum traversal, tag extraction, field projection, frame entry and exit, result transfer, and host encoding and decoding have no separate charged node. All §7.1 cleanup steps, including those after exchange or explicit drop, run with no additional replay charge. A permitted operation must finish its administrative work, including all required destruction, before its enclosing rule can succeed. That work may take runtime steps and physical resources. This convention does not alter ownership, loan duration or destruction order.

##### Entry, staging and outcomes

For a well-formed LF replay, first establish that `f` is an eligible public owned `U32 → U32` definition in the exact checked module. Initialize the synthetic caller for `word(n)` by §19. The root of the replay tree is one direct call. Its children are **one leaf** representing the argument supplied from the synthetic caller and the actual residual body of `f`. Thus a returning eligible call has minimum fuel `1 + max(1, h(body))`. Complete callee and caller cleanup before returning the word. A private helper called by a staged export wrapper incurs its ordinary call and body nodes. Earlier builds, LF elaboration, converting LF indices and comparing proof terms are outside the replay tree. An optimized implementation must reproduce the outcome at the written bound on the specified residual.

| Outcome | Proof checker behavior |
|---|---|
| Returns word `m` at written `k` | Synthesize evidence for `Returns (core f) n m` with that bound. An incompatible expected result gives `StaticError`. |
| Reaches a charged node at zero | The written replay premise fails with `StaticError`. The underlying Risp function may terminate at a larger bound. |
| The checker exhausts physical resources before deciding the bounded replay | Report `Limit(proof)`. A limit while preparing the residual belongs to the phase performing that preparation. |
| A checked, eligible call reaches a semantic fault | Report an implementation defect under the source safety guarantee. |

Interpreter §19’s bounded public invocation counts elementary runtime steps, including cleanup. Its step bound and these heights have no common numerical scale. A divergent function can have safe finite prefixes while every finite replay times out. The mathematical fuel parameter ranges over naturals. LF source spells `k` as a `U32` numeral. A terminating computation whose height exceeds 4294967295 has no sufficiently large written `by-run` bound in this draft.

##### Boundary cases

The following ordinary definitions form one module. `via-word` exercises a view-local initializer that constructs a pair and discards it at view exit. The function `borrowed` lends its local datum to `read-num` for the duration of the call.

```lisp
(def id () ((x U32)) U32 x)
(def inc () ((x U32)) U32 (add x 1))
(def nested () ((x U32)) U32 (inc (inc x)))
(def indirect () ((x U32)) U32 (invoke (fn-val inc) x))
(def flat () ((x U32)) U32
  (begin (let a U32 0) (let b U32 1) x))
(def choose () ((x U32)) U32
  (if (is-zero x) 7 (add (add 9 2) x)))
(def discard () ((x U32)) U32
  (begin (drop (quote ((a b) (c d)))) x))
(def tagged () ((x U32)) U32
  (match-datum (u32->datum x)
    (nil 0) (bool (b) 0) (num (v) v)
    (sym (s) 0) (cons (h t) 0)))
(def read-num () ((shared r Datum)) U32
  (match-ref r
    (nil 0) (bool (b) 0) (num (v) v)
    (sym (s) 0) (cons (h t) 0)))
(def borrowed () ((x U32)) U32
  (begin (let d Datum (u32->datum x)) (read-num (share d))))
(view peek (a) ((src (ref a U32))) (ref a U32)
  (let tmp (Pair U32 U32) (pair 40 2) (project src)))
(def via-word () ((x U32)) U32
  (begin (borrow r (via peek) x) (load r)))
```

For every row, assert its result at `k`, assert the same result at `k+1`, and assert `StaticError` from the replay at `k−1`. For example the successful LF declaration for the first row is `(theorem id-seven (Returns (core id) 7 7) (by-run id 7 2))` inside an `lf` block.

| Public call | Result | Minimum k | Calculation |
|---|---:|---:|---|
| `id(7)` | 7 | 2 | The input and the use of `x` are sibling leaves. |
| `inc(7)` | 8 | 3 | The `add` body has height 2. |
| `nested(7)` | 9 | 5 | The inner call has height 3. The enclosing call has height 4, with its own body of height 2. |
| `indirect(7)` | 8 | 4 | The indirect call’s children have heights 1, 1 and 2. |
| `flat(7)` | 7 | 4 | Each statement has height 2. The block has height 3. |
| `choose(0)` | 7 | 4 | The guard has height 2. The selected literal has height 1. |
| `choose(1)` | 12 | 5 | The same guard has height 2. The selected addition has height 3. |
| `discard(7)` | 7 | 4 | Quote has height 1, drop 2, and the block 3. Tree size does not change this height. |
| `tagged(7)` | 7 | 4 | The scrutinee has height 2. Consuming match has height 3. |
| `borrowed(7)` | 7 | 5 | The binding and call each have height 3. The borrowed tag test has height 2. |
| `via-word(7)` | 7 | 6 | The view initializer has height 2, view body 3, via borrow 4, and block 5. |

In `flat`, both `let` statements are children of the same block. The statement heights are 2 and 2, and the result expression has height 1. The block therefore has height 3 and the public call first succeeds at 4. Give `flat` the body `(begin (let a U32 0) (begin (let b U32 1) x))` instead. The inner block now has height 3, the outer block 4, and the public call first succeeds at 5. Both programs return the input word. The additional level comes from the explicitly nested block.

Use a separate staged file to measure the extra public-wrapper call.

```lisp
(staged 1 (base)
  (emit inc (U32) U32 (code ((x U32)) U32 (add x 1))))
```

This staged `inc(7)` returns 8 at minimum fuel 4. Its private helper has the raw addition as its body, and the public wrapper’s body calls the helper. A backend that inlines the helper still owes the same boundary.

##### Proof obligations

For any fixed finite successful ordered derivation tree `D`, bounded traversal succeeds exactly when `h(D) ≤ k`. Hence raising a sufficient bound preserves traversal success. The companion program `tools/verify/models/smt.risp` checks the tree and child-list cases of a simultaneous structural induction with Z3. It also checks monotonicity and boundary witnesses. Two mutations produce counterexamples when subtracting the first child’s cost from its next sibling’s fuel or passing the parent’s full fuel to a child. These results cover arbitrary finite tree sizes.

`fuel-proof/Replay.lean` proves that bounded evaluation succeeds exactly when a charged derivation fits the written height. `kernel/lean/CoreReplay.lean` instantiates these rules for the ordinary evaluator in `ownership/CoreMachine.lean`. The store, operands, call frames, view-local initializers and token cleanup all flow through that evaluator. For any complete post-state, `execution_iff_replay` relates a finite ordinary execution in both directions to a successful replay with sufficient physical budget and height. `exact_height` gives the threshold for a fixed successful derivation. `replay_word_runs` relates an accepted public word replay to a returning invocation of the host driver. The Rust and Lean implementations are compared on the same residual source by `tools/verify/artifact/machine.risp`.

<a id="s10"></a>

### 10. Core conformance examples

Treat each labelled Risp listing as an independent module. `;; accept` and `;; reject` are the expected source judgments. `result` gives the expected value of the zero-argument entry `run` when present. All negative modules here belong to D₀. The same cases can be used for the Rust compatibility test in [Compiler §9](risp-compiler-spec.md#s9).

**Non-lexical lifetimes.** The `last-use` module in §1 is an additional positive case. This is the negative permutation.

```lisp
;; reject  loan-crosses-write
(def run () () U32
  (begin (let-mut x U32 1) (borrow r shared x)
         (assign-root x 2) (load r)))
```

**Control-flow edges.** The same borrow can be used in one branch and the owner mutated in the other.

```lisp
;; accept  path-local-loan  result 9
(def select () ((b Bool)) U32
  (begin (let-mut x U32 1) (borrow r shared x)
         (if b (load r) (begin (assign-root x 9) x))))
(def run () () U32 (select #f))
```

**Direct field borrowing.** The shared loan on `p.0` permits replacement of `p.1`. The shared loan survives that replacement.

```lisp
;; accept  disjoint-fields  result 10
(def run () () U32
  (begin (let-mut p (Pair U32 U32) (pair 10 20))
         (borrow r shared (field p 0))
         (replace-place (field p 1) 21)
         (load r)))
```

**Borrowing across a signature.** Here the view returns the very same address as the direct borrow above. Its input loan covers `p`, so the caller cannot replace `p.1` before the last use of `r`.

```lisp
;; reject  whole-pair-view
(view first-ref (a) ((r (ref a (Pair U32 U32)))) (ref a U32)
  (project r 0))
(def run () () U32
  (begin (let-mut p (Pair U32 U32) (pair 10 20))
         (borrow r (via first-ref) p)
         (replace-place (field p 1) 21)
         (load r)))
```

The corresponding test in Rust is `let r = first_ref(&p); put(&mut p.1, 21u32); *r`, with the RHS temporary from [Compiler §8](risp-compiler-spec.md#s8) understood. The signature ties the result lifetime to the whole input borrow. Passing `&p.0` to a view whose input is a single field would retain the narrower footprint.

**Exclusive reborrow returned from a function.** The handle permits mutation at the returned projection. Its last use precedes reading the owner.

```lisp
;; accept  unique-view  result 8
(view right-mut (a) ((r (ref-mut a (Pair U32 U32)))) (ref-mut a U32)
  (project r 1))
(def run () () U32
  (begin (let-mut p (Pair U32 U32) (pair 1 2))
         (borrow w (via right-mut) p) (write-ref w 8) (field p 1)))
```

**Escaping a local.** The local and input have the same referent type. Their origins distinguish them.

```lisp
;; reject  local-escape
(view bad (a) ((arg (ref a U32))) (ref a U32)
  (let temp U32 0 (project temp)))
```

**Moves and initialization.** A whole-root assignment can repair a partial move. Reading an aggregate after a conditional move requires initialization on both incoming edges.

```lisp
;; accept  repair-partial-move  result 7
(def run () () U32
  (begin (let-mut p (Pair Datum U32) (pair (quote old) 1))
         (drop (field p 0))
         (assign-root p (pair (quote new) 7))
         (field p 1)))
```

```lisp
;; reject  branch-may-move
(def run () ((b Bool)) Datum
  (begin (let x Datum (quote (a)))
         (drop (if b (begin (drop x) (unit)) (unit)))
         x))
```

```lisp
;; reject  move-behind-reference
(def run () () Datum
  (begin (let x Datum (quote (a))) (borrow r shared x) (load r)))
```

**Loan issuance.** The unused reference `s` in this example still requests an exclusive loan while `r` is live.

```lisp
;; reject  unused-conflicting-borrow
(def run () () U32
  (begin (let-mut x U32 0) (borrow r shared x)
         (borrow s unique x) (touch r) x))
```

**Generic functions.** The `Copy` proof for `U32` discharges the bound. A generic body must also work at an unknown affine type.

```lisp
;; accept  bounded-copy  result 6
(def twice ((T Copy)) ((x T)) (Pair T T) (pair x x))
(def run () () U32
  (begin (let p (Pair U32 U32) ((inst twice U32) 3))
         (add (field p 0) (field p 1))))
```

```lisp
;; reject  generic-double-move
(def twice ((T)) ((x T)) (Pair T T) (pair x x))
```

```lisp
;; reject  copy-bound-at-call
(def twice ((T Copy)) ((x T)) (Pair T T) (pair x x))
(def run () () (Pair Datum Datum) ((inst twice Datum) (quote (a))))
```

**Datum as a Lisp value.** The quoted `a` binds as the symbol payload of the head. The variable spelling `a` needs no lexical declaration. The case analysis consumes the list and transfers the two children into fresh owners.

```lisp
;; accept  quoted-list  result #t
(def run () () Bool
  (match-datum (quote (a 7))
    (nil #f) (bool (b) #f) (num (n) #f) (sym (s) #f)
    (cons (h t)
      (match-datum h
        (nil #f) (bool (b) #f) (num (n) #f)
        (sym (s) (symbol-equal s (symbol a))) (cons (u v) #f)))))
```

**Match consumes its scrutinee even when payloads are unused.** This case detects an emitter that matches on a place without the consuming temporary specified in [Compiler §8](risp-compiler-spec.md#s8).

```lisp
;; reject  matched-datum-was-moved
(def run () () Datum
  (begin (let x Datum (quote (a)))
         (drop (match-datum x
                 (nil 0) (bool (b) 1) (num (n) 2)
                 (sym (s) 3) (cons (h t) 4)))
         x))
```

**Higher-order functions.** The lambda has an ordinary function-pointer type. Its body can be checked and lifted independently.

```lisp
;; accept  higher-order  result 42
(def apply-one () ((k (Fn (U32) U32)) (n U32)) U32 (invoke k n))
(def run () () U32 (apply-one (lambda ((x U32)) U32 (add x 1)) 41))
```

**Evaluation order.** A read of a copyable field can precede a move of its owner. Reversing those events invalidates the read.

```lisp
;; accept  read-then-move  result 5
(def read-first () ((n U32) (p (Pair U32 Datum))) U32 n)
(def run () () U32
  (begin (let p (Pair U32 Datum) (pair 5 (quote tail)))
         (read-first (field p 0) p)))
```

```lisp
;; reject  move-then-read
(def take-first () ((p (Pair U32 Datum)) (n U32)) U32 n)
(def run () () U32
  (begin (let p (Pair U32 Datum) (pair 5 (quote tail)))
         (take-first p (field p 0))))
```

**Operand types.** A quoted numeral is a datum, even though it happens to hold a word.

```lisp
;; reject  quoted-operand
(def run () () U32 (add (quote 1) 2))
```

<a id="s11"></a>

### 11. Type soundness and runtime safety

**Lean coverage.** [The mechanized theorem](../kernel/lean/TypeSoundness.lean) proves value type safety at arbitrary call depths and resource safety on all abstract control paths for the ordinary core. The discussion below also concerns physical ownership, suspended frames and cleanup in the §7 machine. Its full simulation remains open. [Worked examples and proof guide](type-system.md) · [Verification record](verification.md#ordinary-core-type-soundness)

**Core safety theorem.** Let `P ∈ D₀` have a derivation `⊢L P`. Choose a checked ordinary entry function and a ground substitution satisfying its declared bounds. Supply closed owned values of the instantiated payload types and, for shared formals, shared access to live, initialized, externally protected roots of the indicated types. [Interpreter §19](risp-interpreter-spec.md#s19) constructs such a state from portable inputs. Under §7, every finite prefix of the call respects the memory and borrowing properties below. Every nonfinal reachable configuration can take a step. If the call returns `v`, then `v` has the instantiated result type. The theorem permits infinite recursion. It concerns the sequential abstract machine with fresh unbounded storage, finite data trees and wrapping word arithmetic.

#### What the machine invariant says

Write `v :Σ T` for the *value* judgment. It is defined by the constructors of the ground type `T`. A `U32` denotes an integer in `[0,2³²)`. A `Datum` is one of the five finite tagged trees of §2 with appropriately typed children. Both components of a pair have their component types. A function value consists of an existing code label, its bound-satisfying type arguments, and the resulting parameter and result types. In particular, this last clause inspects a declaration. It makes no assumption that calling the function terminates or succeeds.

Instantiate an activation by `θ`. An abstract leaf with type variable `A` may represent an entire pair tree after instantiation. Define `expandθ(I)` by replacing each member of `I` with all ground leaves of its instantiated subtree, under the same path and activation. Let `Present(S)` be the set of genuinely initialized ground leaves in the store. The invariant at a program point is the conjunction of four conditions.

| Component | Condition |
|---|---|
| Owners and initialization | Each in-scope owner of each activation has its own live root of the instantiated type. Every present leaf has the correct value type. A missing leaf is a hole. At the current node `n`, `expandθ(Iₙ) ⊆ Present(S)` for that activation. |
| Reference handles | For every protecting loan `g ∈ In(n)`, its issuance or formal-entry node has executed in that activation. The corresponding descriptor is available in the handle environment, a prepared call operand, or a suspended pin set and records its backing authority. Its runtime target is a live, fully initialized place of the declared referent type and lies within its static footprint. Two distinct overlapping live loan authorities may coexist only when both are shared. Borrowed child descriptors and forwarded formals can refer to the same backing authority. Include the call-duration obligations of §5.1 in suspended frames. Binder identities are qualified by activation. |
| Pending work | Completed operands in evaluation frames have their declared ground types. The hole in each continuation expects the type of the running clause. A function return fills a hole with the callee's declared result type. A suspended caller retains its live roots, its continuation state and the shared descriptors pinned at dispatch. Within an active frame postconditions for pending operands take effect as each operand finishes. |
| Unique ownership | Give each newly constructed `Datum` node a fresh ghost token. Across owner slots, detached operands, return values and pending destruction work, each allocated token occurs exactly once, either live in one owning position or in the set of retired tokens. Reference handles contain addresses and carry no owning token. |

Tokens label logical ownership. A target implementation can represent a literal or scalar more compactly. Destroying or opening a datum node retires its outer token. Opening a cons transfers its two children before the node is discarded. These ghost annotations erase to the finite-tree operations in §7. A `Copy` value carries no tokens. An inactive handle may still have a lexical name after its last use. The invariant applies to a handle whenever it can be used.

#### Three lemmas about places and loans

**1. Initialization survives joins and instantiation.** At a join, the abstract input is the intersection of the predecessor outputs. Each retained leaf is therefore present on the predecessor actually taken. Expansion under `θ` preserves intersection and subtraction on a fixed in-scope layout. Different abstract leaves expand to disjoint sets of ground leaves, and the same leaf has the same expansion on both predecessors. A move of a place clears precisely its instantiated subtree's leaves from the store. A whole-root assignment restores the entire expansion after dropping the old present parts. Thus the subset invariant propagates on either path. Further, `CopyΔ(D)` implies `Copy(θD)` by induction on the copy judgment. The variable case uses the supplied bound. A source-level move at an unconstrained type remains a valid transfer even when the actual argument type is copyable. Structural induction on the typing derivation now instantiates the remaining premises. Parameter and result annotations substitute together, type equality is preserved, and explicit type arguments compose with θ at a call. The copy implication and expansion law just established discharge the bound and flow cases. Thus the proof may use the generic derivation in an activation with concrete, ground values.

For example, take `p : Pair Datum U32`. Suppose only the true arm moves out of `p.0`. The join guarantees `p.1` on both paths. On the false path `p.0` is also present and must be destroyed when `p` leaves scope. Inspecting the runtime holes during cleanup establishes both safe access to `p.1` and single destruction of the datum. Using the intersection as a drop mask would lose the latter property.

**2. A later use keeps its loan live.** On an edge `n → s`, `In(s) ⊆ Out(n)`. By the equations in §5, any member of `In(s)` absent from `In(n)` must belong to `Def(n)`. Also `Use(n) ⊆ In(n)`. Following a finite path backwards from a use therefore puts the handle in every preceding live set back to its issuance, with the issuance checked at the outgoing edge. Static resolution gives dominance because the owner is already in scope at issuance and every handle use occurs after its binder in that lexical scope. A call records its pins at dispatch and releases them at return. Formal entry and synthetic argument loans are definitions. A pattern alias adds uses of its protecting identity. These conventions apply the same path argument separately to each activation, including caller obligations while the callee runs.

**3. Static footprints protect the actual address.** Direct borrowing sets the target to the footprint itself. For a view, the `VIEW-RETURN` origin premise selects its input root. Induction on the field index list appends only valid projections from that input and preserves mutability, so the output address is a descendant of the caller's borrowed path and has the declared ground type. The view's local initializers are closed constants and its projection grammar permits no write to the input. The call and returned handle use the one loan issued by the caller. Fresh view-local storage is destroyed on return. Finally, if two actual target paths overlap, their static footprints overlap. Their roots agree and the two footprints are both prefixes of the longer actual path. Distinct owner roots remain distinct under the injective allocation of fresh locations. This also proves the result for two genuinely disjoint sibling pair fields. Distinct shared formals may denote the same caller address. For those external roots use the alias rule and cross-frame proof below.

#### Call, pattern and replacement lemmas

**Shared argument lemma.** At dispatch each owned operand is a detached value of its instantiated payload type. Each shared operand describes a live, fully initialized address of that type and has a protecting loan in `Pins(n)`. Prove this by induction over the argument list. The owned case uses expression preservation. The `share` case uses initialization and permission at issuance. The `reborrow` case uses the live-handle invariant. After preparing a shared operand, its protecting identity is used at dispatch. By Lemma 2 it is live through every subsequent argument on the path to that dispatch. A conflicting write or move during any later argument therefore fails checking. Additional shared arguments can overlap. If evaluating an argument diverges, pinned roots remain protected throughout every finite prefix that reaches that argument.

A shared formal’s backing descriptor points into a suspended caller or the host. It is read-only. An external root can alias other external roots, all of which grant shared access. A callee can move or update only its own fresh owner roots or a unique handle obtained from those roots. Direct and via borrows always start at owner places and cannot acquire uniqueness over an external root. Induct on the stack of suspended calls. Pushing a call extends this argument by one frame and pins all targets for that frame. Popping first detaches an owned result, destroys the callee’s roots, discards its formals, and then releases the pins. Returned data types contain no reference. This discharges preservation at both dispatch and return, including recursive forwarding and two formals aliasing one caller object.

**Borrowed pattern lemma.** A live shared descriptor of referent type `Datum` denotes a complete finite tree. Inversion gives exactly one of the five tags. A scalar payload has the declared copyable type. For a cons, the two appended selectors have distinct valid child addresses inside the same protecting footprint. Each child use keeps its protecting loan live. Trace the path backwards from the child use through the arm to the loan’s definition. Every overlapping owner write on this path fails its permission premise. The same reasoning composes through nested matches and calls. Opening a shared match leaves every node token in its original owner. Leaving the arm discards the descriptors or scalar copies. All arm results have the common owned result type.

**Exchange and cleanup lemma.** Suppose `OK(C,T)`, the destination check succeeds, and the pending value is a complete detached `v : D`. The ownership partition gives disjoint token sets for `v`, the old subtree and every other owning position. In one EXCHANGE replace the destination with `v` and transfer the exact old partial subtree to `W`. The store and continuation now satisfy the successor’s initialization state. A unique loan used again still denotes a complete `D`. Each token moved between the three positions occurs exactly once. Other live loans are protected by the access premises, including any loans pinned in suspended frames. During CLEAN the store is constant. Induct on the worklist transitions. Decomposing a pair transfers both children, opening a cons retires its one token and transfers both children, and removing a tagged leaf retires exactly its one token. A hole and an ordinary scalar have no token to retire. Using the sum of the numbers of nodes and holes in the pending forest as a measure, each nonempty cleanup step decreases it by one. CLEAN therefore terminates, preserves the partition at every prefix, and resumes the typed continuation. Scope exit uses the same induction on the forest detached from the departing roots. A scalar-to-datum constructor, conversely, introduces exactly the fresh token for its tag and preserves the partition.

#### Local preservation and progress

Write `OK(C,T)` when the active control point and saved continuations are positions in checked bodies with consistent hole and result types, the nonfaulting configuration satisfies the invariant at those positions, and the outermost continuation expects `T`. At a final configuration the detached result must have type `T` and the remaining store must satisfy its obligations. The next two statements are about the actual evaluator, whose lookup, dereference and tag operations can fail on malformed inputs.

```text
Preservation   OK(C,T) and C → C′ imply OK(C′,T).
Progress       OK(C,T) implies that C is final with v :Σ T,
               or the next transition exists and produces a nonfaulting C′.
```

**Proof.** Inspect the next §7 clause or suspended premise. Its typing derivation gives the expected operand types, its §5 node gives the permission and initialization premises, and the runtime invariant supplies the actual data. The cases below establish both that the operation is defined and that its output satisfies the successor's invariant.

| Transition | Why it can step and what it preserves |
|---|---|
| Literals, names, primitive operations and data constructors | Lexical resolution supplies the owner or label. Word operations are total modulo 2³². Boolean and symbol operations have the specified operand tags. Induction on a quoted tree builds a correctly tagged `Datum` with fresh tokens. Pair and cons construction consume detached operands once, adding a fresh token for the new cons node. |
| Read, copy and move of a place | Place typing and Lemma 1 supply the ground path and every required present leaf. A copy returns a token-free value and preserves the source. A move puts that value in a detached position and clears the source leaves. The access check forbids a move overlapping any active loan. A plain read can overlap only shared loans. |
| Borrow, view, load and touch | Issuance requires a fully initialized place, a writable root for a unique borrow, and the appropriate permission against every old live loan. Lemma 3 supplies the returned target of a view. Lemma 2 shows that a successor can gain only the handle just issued. A live handle used later still points to its initialized target. A load copies a token-free value of the referent type. A touch inspects only the valid handle. |
| Assignment and replacement | The right-hand side first yields a detached, correctly typed value. `assign-root` accepts a mutable root with holes. `replace-place` requires a fully initialized mutable destination. `write-ref` requires the live unique handle. The permission check excludes every conflicting other loan, using Lemma 3 for projected targets. EXCHANGE installs a complete value and transfers ownership of the old partial subtree to CLEAN. Its individual cleanup steps retire old nodes according to §7.1. A write through the unique handle leaves its own referent initialized. |
| Conditional and datum case | Canonical forms give a boolean or one of the five covered datum tags, so an arm exists. Only that arm executes. Pattern binders receive detached, correctly typed payloads, including each cons child exactly once. On exit Lemma 1 supplies the join state. The live set along the chosen edge is a subset of the pre-fork union. |
| Bind, discard and leave scope | Install a complete initializer in a fresh root. Dropping a detached value traverses a finite tree. Scope exit first detaches the result, then visits actual initialized parts in reverse binding order and releases each departing owner's root. Holes contribute no token. The permission check and lexical lifetime of handles exclude any subsequent use of a root being released. |
| Direct call, function pointer, lambda and return | A function value has a checked label and exact instantiated signature. Arguments have been evaluated in order and moved or copied into detached positions. The callee takes them into fresh roots. Owned data and function pointers contain no references to caller storage, and lambdas have no captured environment. A shared formal has only the pinned, read-only authority established by the call lemma. Fresh owned roots and that lemma preserve all suspended frames for arbitrarily many recursive activations. On return the detached result has the declared type, the callee's remaining owners are dropped, and the result fills the caller's typed continuation. A view uses its separate input-origin rule in the borrow case above. |
| Administrative evaluation steps | Pushing a pending operand records the type expected by the enclosing rule. Resuming uses the operand at exactly that type. Branch, block, call and return continuations use the successor specified by the same derivation. Fresh roots are allocated monotonically. Retired storage cannot be reached through a live handle. |

In the destruction cases CLEAN takes a step for each visited node or hole. Transfer the unvisited children to the pending destruction list and retire the parent exactly once. An individual token is either skipped because its former slot is a hole, transferred to its next owner, or retired from its one live occurrence. These alternatives preserve the token partition at intermediate steps as well as at return. For every event, existing live loans either survive with the same initialized address or retire on the chosen edge. Lemma 2 covers the only way a new live loan appears. This completes the case analysis.

**From local steps to whole executions.** Decorate each distinct initially owned tree exactly once with fresh tokens. Place owned operands in fresh parameter roots. For a shared operand bind its formal descriptor to the already protected external address, retaining one owning occurrence even when several formals alias it. Formal entry defines those shared identities together. With no shared inputs the initial handle environment is empty. Bound satisfaction and the declared signature establish `OK(C₀,T)`. Induction on the length of a finite prefix using preservation establishes `OK(Cₙ,T)` at its end. Progress rules out a reachable nonfinal state without a legal next operation. This proves the core theorem, including for mutual recursion without a call-depth assumption. Equivalently, in the fuel presentation an induction on fuel over the same cases gives only `timeout` or a correctly typed return. At zero fuel evaluation immediately times out. At positive fuel each recursive premise has smaller fuel, and a completed premise supplies the invariant for the next one.

**Runtime consequences.** A well-typed execution cannot read a moved or uninitialized field, access a released root, return a view-local address, or retire the same owned datum twice. From issuance to a later use of a handle in the same activation, overlapping shared loans allow reads. A unique loan permits accesses through its own handle, and excludes conflicting accesses through another handle or directly through the owner. The use-to-issuance lemma and footprint lemma transfer these properties from the graph to every actual trace. At return, any still-live owned tokens from a closed call belong to the detached result or to surviving external roots supplied by its caller. A host driver cleans its input roots before reporting the result ([Interpreter §19](risp-interpreter-spec.md#s19)). Resource exhaustion in a physical runtime, host FFI, and concurrency lie outside this abstract machine.

**Decidability.** Protecting identities and formal modes are determined by lexical resolution and signatures. A direct call’s pin set is finite and computed before liveness. The core checker visits each declared body once with its stated bounds, including recursive definitions. Type equality, path overlap, the structural copy predicate, and view origins are decidable on finite terms. Each body's finite acyclic graph admits a forward pass for initialization and a backward pass for loans. Their local premises then decide the declarative judgment. An implementation inherits the theorem when its accepted programs satisfy these rules and its execution implements §7.

**Status.** The argument above is a source-level paper proof. The original 21 core examples in §§1, 6 and 10 exercise ten positive and eleven negative cases, with nine stated runtime observations. Section 18 checks selected local implications separately. The new binding, invocation and cleanup cases are derived here and illustrated in [Interpreter §20](risp-interpreter-spec.md#s20). A mechanization of the full evaluator and the preservation and progress proofs is an independent verification task. Oxide gives a precedent for a progress-and-preservation proof for ownership, and R6RS Appendix A gives a precedent for an operational semantics of a delimited Lisp core. [Weiss et al., Oxide](https://arxiv.org/abs/1903.00982v4) · [R6RS Appendix A](https://r6rs.org/final/html/r6rs/r6rs-Z-H-15.html)

<a id="s12"></a>

### 12. Sources by design question

| Design question | Reference |
|---|---|
| How do symbols, literal data, procedure calls and lexical bindings work in Scheme? | [R7RS-small, §§2–4, 7.1](https://standards.scheme.org/official/r7rs.pdf) |
| What does quoting a form do to evaluation? | [Common Lisp HyperSpec, Special Operator QUOTE](https://www.lispworks.com/documentation/HyperSpec/Body/s_quote.htm) |
| What is an example of a formal Lisp evaluation relation? | [R6RS, Appendix A, Formal semantics](https://r6rs.org/final/html/r6rs/r6rs-Z-H-15.html) |
| When does using a place copy or move it? Which operand is evaluated first? | [Rust Reference, expressions](https://doc.rust-lang.org/reference/expressions.html) · [Operator expressions](https://doc.rust-lang.org/reference/expressions/operator-expr.html) |
| How do bounds and fn-pointer coercions work? | [Rust Reference, trait and lifetime bounds](https://doc.rust-lang.org/reference/trait-bounds.html) · [Function pointer types](https://doc.rust-lang.org/reference/types/function-pointer.html) |
| What governs borrowing, outlives, and variance? | [Rust Reference, subtyping and variance](https://doc.rust-lang.org/reference/subtyping.html) · [MIR borrow check](https://rustc-dev-guide.rust-lang.org/borrow-check.html) · [RFC 2094](https://rust-lang.github.io/rfcs/2094-nll.html) |
| How can a function inspect owned data through a shared parameter? How can replacement detach an old value? | [The Rust Programming Language, references and borrowing](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html) · [Rust Reference, pattern binding modes](https://doc.rust-lang.org/reference/patterns.html#binding-modes) · [Rust standard library, mem::replace](https://doc.rust-lang.org/std/mem/fn.replace.html) |
| How can source safety be proved for borrowing and a fuelled evaluator? | [Oxide: The Essence of Rust](https://arxiv.org/abs/1903.00982v4) · [Amin and Rompf, Type Soundness Proofs with Definitional Interpreters](https://doi.org/10.1145/3009837.3009866) |

<a id="s13"></a>

### 13. Typed code and phase-indexed scope

A staged module declares a positive integer `N`. Phases `0,…,N−1` execute during the build. Phase `N` is the ordinary runtime of §7. Read the type `(Code (S₁ … Sₖ) T)` at phase `i` as “code for the next phase that takes `k` arguments and yields `T`.” A code value has closed lexical scope and can describe a computation with explicit parameters. For example, `(code ((x U32)) U32 (add x 1))` constructs code for a one-argument function. Constructing it performs no addition.

The explicit `(quote d)` form has its §2 data meaning at the final phase. At the final phase `(quote (add x 1))` is an owned `Datum`. A typed code quotation checks the binding and type of `x` in its body. An ordinary quoted list can contain the literal word `splice` without triggering any generation. Typed quotation and splicing have precedents in MetaOCaml. Explicit phase-indexed environments have a Lisp precedent in Racket. Here phase indices increase towards runtime. [MetaOCaml, brackets and escapes](https://okmij.org/ftp/ML/MetaOCaml.html) · [The Racket Guide, General Phase Levels](https://docs.racket-lang.org/guide/phases.html)

#### Module and term grammar

Metavariables `B` are scalar build types. Type expressions and annotations below are interpreted at the indicated phase. The notation is surface S-expression syntax except for subscripts and repetition.

```text
module    ::= (staged N (base item*) export+)
export    ::= (emit f (D*) D b₀)
B         ::= Unit | Bool | U32 | Symbol
T_N       ::= D                              from §3
T_i       ::= B | (Code (T_{i+1}*) T_{i+1})    for 0 ≤ i < N

b_i       ::= x | n | #t | #f | (unit) | (symbol s)
            | (add b_i b_i) | (is-zero b_i) | (symbol-equal b_i b_i)
            | (if b_i b_i b_i) | (glet x T_i b_i b_i)
            | (fold-u32 b_i (a T_i b_i) b_i)
            | (code (param_{i+1}*) T_{i+1} e_{i+1}) | (lift B b_i)
e_i       ::= b_i for i < N, or a core expression from §3 for i = N

Additional expression form at 1 ≤ j ≤ N, inside a template:
            (splice (T_j*) T_j b_{j−1} e_j*)
```

A splice is admitted recursively in expression positions inside a template, including build expressions inside a splice producer. The template parameters are `(x T)`, with `(mut x D)` also available for final-phase owners. The parentheses around the input types of `splice` give its **expected interface**. To embed a scalar computed in the preceding phase, write `(splice () B (lift B b))`. The `lift` constructs a nullary code value and the `splice` consumes it at the written interface.

The staged structural domain `Dₛ` consists of these parsed and resolved modules. Export, slot and code interfaces carry data by value. A final template or base function may call a named borrowing function, use `match-ref`, or construct datum nodes. A `share` or `reborrow` marker belongs only to an ordinary direct-call actual. Every such borrow is created when the residual function executes. The depth fits the numeral syntax of §2. Export signatures and all template interfaces are closed at their own phase. A final-phase interface contains ground §3 data types. A base definition may still be generic or declare a view. Resolve all base and export names together, requiring distinct global names. The base section can call an export by its signature. Staging words are reserved in the envelope and templates. A bare §3 program continues to use its original grammar and translation.

Assign each binder a fresh identity and a phase. Variable resolution examines the lexical environment for the expression's own phase. At a quotation, start a fresh next-phase environment containing its parameters. At a splice, resolve its producer in the immediately preceding environment, and its arguments in the current one. Final-phase code may name base functions, views, and exports. Final-phase §3 scope rules also apply inside templates. Name resolution treats the operand of ordinary quotation as opaque data. Invalid phase depth, malformed interface syntax, and unbound or wrong-phase names are front-end errors. Runtime types come from §3. The name `run` in the examples is an ordinary user-defined function. Ordinary type errors, wrong splice value arity, producer/interface mismatches, and ownership violations belong to `Dₛ` and are decided by source typing.

#### Static rules

Let `G_i = Γ₀ | … | Γᵢ` be the stack of lexical environments. The judgment `Σ ; G_i ⊢ᵢ e : T` also carries §4–6's place, loan, and initialization information at the final phase. Each premise about final-phase arguments includes the normal left-to-right ownership transfer.

```text
Σ ; G_i | params(S̄) ⊢ᵢ₊₁ body : T
─────────────────────────────────────────── CODE
Σ ; G_i ⊢ᵢ (code (params…) T body) : Code(S̄ ⇒ T)

Σ ; G_{j−1} ⊢ⱼ₋₁ producer : Code(S̄ ⇒ T)
Σ ; G_j ⊢ⱼ args : S̄                     in order at exact arity
─────────────────────────────────────────── SPLICE
Σ ; G_j ⊢ⱼ (splice (S̄) T producer args…) : T

Σ ; G_i ⊢ᵢ b : B            B ∈ {Unit, Bool, U32, Symbol}
─────────────────────────────────────────── LIFT
Σ ; G_i ⊢ᵢ (lift B b) : Code(() ⇒ B)
```

Here `()` before `⇒` denotes the empty argument list. A §3 unit argument is a single argument of type `Unit`. Code types agree exactly in arity, parameter types and result type. Every template body must check, including one in an unselected build branch or a zero-iteration fold. To check the final-phase body, treat each splice as a call to a fresh monomorphic global of its annotated interface, and check its producer at the earlier phase. This supplies the existing borrow checker with ordinary calls, moves and place accesses.

Build variables are immutable. Build scalars and code values may be reused. The scalar primitives and conditional have their §4 types and §7 values. In `(glet x A init body)`, check `init : A` in the previous scope and check `body` in the scope extended by `x : A`. In `(fold-u32 n (a A init) step)` require `n : U32`, `init : A`, and `step : A` with `a : A` bound only in the step. The fold has type `A`. It evaluates the count, then the initializer, then executes exactly that many steps, replacing the accumulator each time. These build constructs provide finite iteration. General recursion is available in the emitted core.

For an export with inputs `S̄` and result `T`, define `E_{N−1} = Code(S̄ ⇒ T)` and `E_i = Code(() ⇒ E_{i+1})` for earlier phases. Check its generator at `E₀` in the empty initial environment. Check all base items under the complete signature table. Thus for `N=2`, a generator must return code for a *nullary build computation* whose result is the code for the residual function.

<a id="s14"></a>

### 14. Specialization and nested generation

This module constructs an identity function, then wraps it three times. The accumulator `prev` is a build-time code value. The argument `x` will belong to the caller of the generated function.

```lisp
;; staged-accept  specialize-three  result 42
(staged 1
  (base (def run () () U32 (plus-three 39)))
  (emit plus-three (U32) U32
    (fold-u32 3
      (prev (Code (U32) U32) (code ((x U32)) U32 x))
      (code ((x U32)) U32
        (add 1 (splice (U32) U32 prev x))))))
```

With fresh names shortened, the residual helper functions satisfy $h_0(x)=x$ and $h_j(x)=1+h_{j-1}(x)$ for $j=1,2,3$, using the core’s wrapping addition. The export calls $h_3$. The fold has finished by the time the runtime receives `39`. The generated helper chain implements the specialization directly.

Here phase 0 generates the phase-1 generator. Phase 1 computes `7` and emits the final function. The result of `(plus-seven 35)` is `42`.

```lisp
;; staged-accept  generator-of-generator  result 42
(staged 2
  (base (def run () () U32 (plus-seven 35)))
  (emit plus-seven (U32) U32
    (glet k U32 3
      (code () (Code (U32) U32)
        (glet t U32 (splice () U32 (lift U32 k))
          (code ((x U32)) U32
            (add x (splice () U32 (lift U32 (add t 4))))))))))
```

| Phase | Computation in this example |
|---|---|
| 0, build | Bind `k = 3` and prepare a closed generator with a literal-producing slot for `3`. |
| 1, build | Obtain `t = 3`, compute `t + 4`, and prepare a function with a literal-producing slot for `7`. |
| 2, runtime | Call the generated function on `35`. Its parameter and the addition now have ordinary core ownership and evaluation rules. |

<a id="s15"></a>

### 15. Construction, hygiene, and residualization

A code value at phase `i` is a package `⟨id, params, body, slots⟩` for phase `i+1`. The slots point to previously constructed closed packages of declared signatures. Local variables in the body refer to their binders by identity. The slot map includes inherited slots referenced anywhere in the body, including nested producers. The package has no pointer into the build evaluator's store. The dynamic package graph is finite and acyclic. Allocate ids in construction order and create a new package after its slot packages exist. The same package may be called more than once.

**Constructing a quotation.** At phase `i`, walk the future syntax, starting at relative depth `d=1`. The following recursion also defines how deeply nested escapes are handled.

1. Ordinary forms visit expression children in textual order. Walk the owned expression actuals of a direct call and the arm bodies of both matches. Shared actual markers contain only a resolved place or handle. Preserve them and the borrowed pattern binders. Preserve binders, types and place paths. For a fold, visit its count, initializer and step in that order. Copy `(quote datum)` and `(symbol s)` atomically. Entering a nested `code` visits its body at `d+1`.
2. At a splice with `d=1`, take a fresh slot. Evaluate the producer **once now** in the constructing build environment. Place its package in the slot, then walk the splice's actual arguments at depth 1. Replace the splice with an internal application of that slot to those arguments. A slot appearing beneath a future conditional is prepared even when that future branch will never run.
3. At a splice with `d>1`, walk the producer at `d−1` and its arguments at `d`. Keep this splice for its constructing phase. These visits also reach an outer-phase escape nested inside the producer of an inner-phase escape. When a prior pass has already created a slot application, preserve the slot identity and visit its argument expressions at the current depth.
4. An ordinary build-time `if` evaluates only its selected branch. When a quotation is actually constructed, its immediate producers follow rules 1–3. These two evaluation points explain why checking a quotation and constructing it can occur at different times.

Evaluating `lift` computes its argument once, then builds a nullary package with a literal body representing the value at the next phase. Use `(unit)`, `#t/#f`, a decimal `U32` numeral, or `(symbol s)` as appropriate. No implicit cross-phase lifting occurs. A build-phase variable, local address, shared reference, or exclusive loan has no representation as a future capture. A future function can take an owned `Datum` as an explicit argument and can create, use, and end its own loans when it executes.

**Executing the phases.** Evaluate all phase-zero export generators in source order. At each successive intermediate phase apply each export’s current nullary package once in that same order to obtain its next package. Use one fresh package-id counter for the whole build. To apply a build-stage slot, evaluate its arguments left to right once, bind their values to the parameters in a fresh environment, and evaluate its body there. Build scalars and code packages are immutable. The build termination argument in §16 uses a value predicate for code packages and finite induction for each fold. Timeout or storage exhaustion in an implementation is inconclusive.

At the final phase emit one fresh private §3 `def` per reachable final-phase package. Replace every slot application with a direct call to the corresponding private function, preserving argument order. Emit each public export under its declared name as a monomorphic wrapper forwarding its arguments in order to its private function. Here “export” means usable by base code under that name, with the normal Rust visibility of [Compiler §8](risp-compiler-spec.md#s8). Retain the base definitions. All emitted globals and locals use fresh binder identities disjoint from base and export names. The ordered residual AST lists base items in source order, reachable private helpers by increasing allocation id, and export wrappers in source order. Generated identifiers are fresh up to consistent renaming. The set of host-callable names is recorded separately ([Interpreter §19](risp-interpreter-spec.md#s19)).

This is hygienic composition by function application. A same-spelled caller local cannot capture a template parameter. Dropping or duplicating a parameter in a template does not drop or duplicate evaluation of its argument expression. The normal call evaluates that argument once. Two calls receiving the same non-`Copy` owner still perform two source-level uses and the second can be a move error. A generated helper receiving a whole aggregate also has the ordinary call-boundary behavior of §6. The residual is an ordinary core program governed by §§3–7. Its Safe Rust translation uses the prelude of [Compiler §8](risp-compiler-spec.md#s8).

<a id="s16"></a>

### 16. Safety of build-time staging

**Staging theorem.** Let `P ∈ Dₛ` with `Σ ⊢stage P`. With the unbounded resources of §15, building `P` terminates and produces a finite, closed core program `Q ∈ D₀` satisfying `⊢L Q`. “Closed” here allows the declared globals of the complete linked program and the local binders of each function. Every closed call to a generated export on well-typed inputs consequently has the progress, preservation, and ownership guarantees of §11. A generated function can diverge at runtime.

```text
Σ ⊢stage P   ⇒   ∃Q. P ⇓build Q ∧ Q ∈ D₀ ∧ ⊢L Q

P ⇓build Q from this construction, and a closed typed call c into Q
             ⇒   each finite prefix of c is safe
                  and any result has the declared type of c.
```

#### Typed packages and termination

A *certified package* has distinct typed formal binders, a body checked under those binders and the declared globals, and a finite slot table. Each slot names a certified package of its written interface at the correct phase. The installed slot acts as an abstract call while checking the body. The package contains no free build variable or address from an earlier activation. This structural certificate is well founded because each edge to an installed package points to an earlier allocation id, including edges inherited by nested producers.

For each build phase `i` define the value predicate `Vᵢ(T)` by descending induction from the final phase. A scalar is the canonical value at its specified scalar type. A value at `Code(S̄ ⇒ U)` must be a certified package for phase `j=i+1`. If `j<N`, applying it to any tuple of values satisfying `Vⱼ(S̄)` must terminate and return a value in `Vⱼ(U)`. If `j=N`, require a core typing derivation for the body with its ordinary formals and typed slots. This final typing certificate allows recursive core functions. These predicates refer to the independently defined evaluator. Extending the package table with fresh entries preserves each existing certificate and value predicate up to renaming of subsequently allocated packages. All previously resolved slot identities and definitions stay fixed.

**Fundamental lemma.** Once its outward escapes are installed, a checked build expression terminates in a related value under any environment of related current-phase values and related slot interpretations. The companion statement for a template says that preparing its immediate escapes in related earlier environments yields a body checked in its future formal context with well-typed installed slots.

**Proof.** Use simultaneous induction on the finite expression and template typing derivations, generalized over environments, fresh table extensions, and future formal arguments.

- A variable takes its related value from the environment. Literals and total scalar primitives yield canonical values. A `glet` extends the environment after evaluating its initializer. A conditional uses the induction hypothesis for the guard and the selected branch. Typing has checked both branches irrespective of that selection.
- For `fold-u32` the hypotheses for the count and initial accumulator give a finite natural number `n` and a related accumulator. Induct on the number of steps completed, using the step-body hypothesis under the updated accumulator each time. After `n` steps the result still satisfies the same predicate, even when the accumulator is a code package.
- For `lift`, the earlier subexpression terminates with a scalar. Reifying that scalar emits a closed, nullary literal body of the stated type. If its target is another build phase, its application immediately returns the related scalar. An ordinary quoted datum is copied as opaque syntax by the template walk.
- At a depth-one splice the producer is a proper subderivation at the preceding phase. It yields a related package with exactly the slot signature. Replacing the splice by its typed slot call preserves its argument derivations in their current environment. An application at a build phase terminates by the package's defining value predicate. At the final phase it has the ordinary §4 call rule. For a deeper splice, the producer subderivation is visited at depth one less and the argument subderivations at their present depth. A nested quotation visits its body at depth one greater. These are proper subtrees even where depth increases, so structural induction covers escapes inside another escape's producer.
- For `code`, the template hypothesis justifies installing its immediate producers in the current environment. Each package has already been allocated. Fresh binder identities and the phase rule confine ordinary variable references to the target-phase formal or local scope. The remaining body is checked under those formals and the certified slots. For a build-phase target, specialize the body hypothesis to *any* related actual arguments and the installed slot interpretations, giving the required termination and result predicate for the new package. For a final-phase target, the residual operand and loan derivations give its core certificate. This proves the package relation without expanding a package into its caller.
- The other final-phase expression and statement constructors simply rebuild their §4–6 derivations from their checked children. In particular, processing a quotation does not execute a future borrow. Any borrow in its body must satisfy the ordinary loan analysis at the future program point.

This supplies the build termination argument even when a fold constructs code that later takes code as an argument. Static checking inspects each finite subderivation and written slot signature without executing the fold. Acyclic allocation alone establishes finiteness of the stored dependency graph. The value predicate establishes termination when a build package is applied.

#### Linking and residual safety

**Typed linking lemma.** Suppose each slot in a final body has been checked as a call of signature `S̄ → U`. Give each reachable package a fresh ordinary function name with that same signature. Renaming the slot callee to its assigned function leaves the body well typed.

**Proof.** Induct on the body, preserving lexical binder identities. Only a slot-call case changes its typing rule's global lookup. The new lookup has the same arity, argument and result types. The arguments still evaluate in the same order and by the same copy-or-move annotations. In the caller's event graph the evaluation of each argument and the single normal return edge are identical. Thus the initialization transfer, loan uses, definitions and access conditions at every corresponding node agree. Cases for binders and lifted lambdas follow by fresh-name weakening. Quote-as-data has no executable callee to rename. Apply this argument to all reachable packages under the simultaneous signature table. Base definitions retain their derivations under that table. The export wrapper passes each distinct value parameter once, so its body checks even when all inputs are affine. An ordinary call to a borrowing base function has the same written actuals, guard identities up to renaming, and dispatch pin set before and after linking. A borrowed pattern preserves its protecting identity and arm scope. Earlier-stage packages contain syntax for these operations and acquire no runtime handle.

Finally apply the fundamental lemma at phase 0 to each closed generator. The tower type in §13 gives a certified nullary package at each intermediate phase. Applying these finitely many packages produces the final certified package. Traversing its finite slot graph and applying typed linking produces the claimed `Q`. All generated helpers have resolved globals and typed formals. No earlier-stage owner or loan occurs free in them. The staging theorem now follows from §11 applied to `Q`. An unselected quotation containing an invalid move fails the initial typing premise, regardless of the value chosen by the build conditional.

The choice of evaluation order and phase fixes each scalar calculation, branch, fold count, and slot. With the fixed allocation order of §15 the abstract residual is deterministic. An implementation that chooses other fresh binder names obtains the same binder structure up to renaming. Modal calculi give a related treatment of dependencies between stages. [Davies and Pfenning, A Modal Analysis of Staged Computation](https://www.cs.cmu.edu/~fp/papers/jacm00.pdf)

The compiler specification gives the test images for written templates and their executable residual. [Staged compiler comparisons](risp-compiler-spec.md#staged-comparisons)

The Lean module `lean/Staging.lean` models typed generators after phase resolution and slot extraction. Its evaluator is total by structural recursion and finite iteration. A final package contains its signature, body and captured definitions. The linking theorem preserves any compositional source judgment whose slot-call rule depends on the written call signature and ordered actuals. Run `cargo tasks verify-artifacts` to check public maps and residuals, evaluate the source generators independently, and compare the resulting recursive packages after renaming private slots. Pass `--file FILE` to compare an additional staged input. Connecting the entire Rust front end and all concrete ownership judgments to this Lean model remains a separate proof obligation.

<a id="s17"></a>

### 17. Staging conformance examples

Each block is an independent module. For `staged-accept` cases, `run` names a ground entry when present. Each accepted case must generate a well-typed core module. A `staged-reject` case belongs to `Dₛ` and violates a source typing or ownership rule. A `stage-scope-error` occurs during resolution. The cases also supply expected outcomes for the optional Rust comparisons.

**Hygiene.** The first `k` contributes a build-time value of 9. The second `k` is a runtime parameter with value 2. The splice passes 2 to `inner` and the generated call returns 11.

```lisp
;; staged-accept  hygiene  result 11
(staged 1
  (base (def run () () U32 (hygienic 2)))
  (emit hygienic (U32) U32
    (glet k U32 9
      (glet inner (Code (U32) U32)
        (code ((x U32)) U32 (add x (splice () U32 (lift U32 k))))
        (code ((k U32)) U32 (splice (U32) U32 inner k))))))
```

**Borrow in generated code.** The loan is created when the emitted function runs. Its final read precedes reassignment of the owner, so the result is 5.

```lisp
;; staged-accept  residual-loan  result 5
(staged 1
  (base (def run () () U32 (read-update 3)))
  (emit read-update (U32) U32
    (code ((mut x U32)) U32
      (begin (borrow r shared x) (let old U32 (load r))
             (assign-root x 2) (add old x)))))
```

**Nested escape.** The inner `splice` occurs in the producer of the outer `splice`. The depth-aware walk lifts 5 across the first boundary. Phase 1 adds 2 and lifts 7 across the second.

```lisp
;; staged-accept  nested-escape  result 7
(staged 2
  (base (def run () () U32 (seven)))
  (emit seven () U32
    (glet s U32 5
      (code () (Code () U32)
        (code () U32
          (splice () U32
            (lift U32 (add (splice () U32 (lift U32 s)) 2))))))))
```

**Quote as data.** The symbol `missing` needs no binding. The result is the four-element datum `(splice () Bool missing)`.

```lisp
;; staged-accept  opaque-datum  result (quote (splice () Bool missing))
(staged 1
  (base (def run () () Datum (data)))
  (emit data () Datum (code () Datum (quote (splice () Bool missing)))))
```

**An earlier local cannot become a later free variable.** The final template has `x` in scope. Use `(splice () U32 (lift U32 k))` to embed the value of the earlier `k`.

```lisp
;; stage-scope-error  unlifted-local
(staged 1 (base)
  (emit bad (U32) U32
    (glet k U32 9 (code ((x U32)) U32 (add x k)))))
```

**A future loan is unavailable to a build producer.** The call to `lift` would need `r` before the generated owner and its loan exist.

```lisp
;; stage-scope-error  loan-at-earlier-stage
(staged 1 (base)
  (emit bad (U32) U32
    (code ((x U32)) U32
      (begin (borrow r shared x)
             (splice () U32 (lift U32 r))))))
```

**Code reuse and owner reuse.** The generator may splice `id` twice. The generated pair attempts to move the single runtime owner `x` into both calls.

```lisp
;; staged-reject  splice-double-move
(staged 1 (base)
  (emit bad (Datum) (Pair Datum Datum)
    (glet id (Code (Datum) Datum) (code ((z Datum)) Datum z)
      (code ((x Datum)) (Pair Datum Datum)
        (pair (splice (Datum) Datum id x) (splice (Datum) Datum id x))))))
```

**Discarding a formal still consumes the argument.** The splice's argument is evaluated by value before its helper runs. The final `x` is therefore a use after move.

```lisp
;; staged-reject  discarded-argument-moves
(staged 1 (base)
  (emit bad (Datum) Datum
    (glet ignore (Code (Datum) U32) (code ((z Datum)) U32 0)
      (code ((x Datum)) Datum
        (begin (drop (splice (Datum) U32 ignore x)) x)))))
```

**Wrong producer interface.** The typed slot expects nullary code returning `Bool`. The producer constructs nullary code returning `U32`. The mismatch is already visible in the compile-only crate.

```lisp
;; staged-reject  wrong-slot-result
(staged 1 (base)
  (emit bad () Bool
    (code () Bool (splice () Bool (lift U32 7)))))
```

**Ownership error in code that the build would discard.** The selected branch could yield a well-typed residual that returns zero. The other quotation writes `x` while `r` is still needed, so this module must be rejected before generation.

```lisp
;; staged-reject  discarded-bad-template
(staged 1 (base)
  (emit bad () U32
    (if #t (code () U32 0)
        (code () U32
          (begin (let-mut x U32 1) (borrow r shared x)
                 (assign-root x 2) (load r))))))
```

**Draft 0.3 validation.** A source-side check processed the twelve staged modules in §§14 and 17. Six were accepted, four were rejected by type or ownership rules, and two failed phase scope resolution. Each accepted module generated ordinary core definitions, passed a second check on that residual, and produced its stated result. A further 20 specialization cases combined depths one through five with fold counts 0, 1, 4 and 7. Their residuals all returned the expected values. The 21 single-stage examples in §§1, 6 and 10 were also rechecked.

<a id="s18"></a>

### 18. Executable checks of local safety lemmas

The SMT-LIB input below negates eight implications used in §11. Queries 1–3 take an arbitrary ground leaf and its set-membership bits. Query 4 takes an arbitrary reference on a control-flow edge. Query 5 checks two distinct loans at a node issuing at most one loan. Function entry can introduce several shared formals at once. Their compatibility is established by the shared argument lemma. Queries 6–7 use nonnegative counts for an arbitrary ownership token. Query 8 uses arbitrary strings of field indices after the first differing field. Different roots are already disjoint. These encodings have no fixed bound on the number of source variables, labels, or path lengths.

Z3 4.13.3 returned `unsat` for all eight queries. As negative controls, taking union at a join, omitting the issuance check against an existing loan, and copying a token during a move each produced a satisfiable counterexample in the corresponding query. These outcomes cover the eight implications in this first block. The correspondence between their premises and the source rules, progress over all syntax, and typed staging are established by the paper arguments in §§11 and 16. The block can be saved as `safety.smt2` and replayed with `z3 safety.smt2`.

```smt2
(set-logic ALL)
(declare-const known Bool)
(declare-const present Bool)
(declare-const affected Bool)
(define-fun fits ((i Bool) (s Bool)) Bool (=> i s))

; 1. Move: each required leaf exists, and clearing it preserves the lower bound.
(push 1)
(assert (fits known present))
(assert (=> affected known))
(assert (not (and (=> affected present)
                  (fits (and known (not affected)) (and present (not affected))))))
(check-sat)
(pop 1)

; 2. Whole assignment may fill a hole.
(push 1)
(assert (fits known present))
(assert (not (fits (or known affected) (or present affected))))
(check-sat)
(pop 1)

; 3. Intersection at a join is valid on the actual predecessor.
(declare-const iL Bool)
(declare-const iR Bool)
(declare-const sL Bool)
(declare-const sR Bool)
(declare-const takeL Bool)
(push 1)
(assert (and (fits iL sL) (fits iR sR)))
(assert (not (fits (and iL iR) (ite takeL sL sR))))
(check-sat)
(pop 1)

; 4. A use is live. Becoming live on an edge requires issuance.
(declare-const use Bool)
(declare-const def Bool)
(declare-const liveOut Bool)
(declare-const succ Bool)
(define-fun liveIn () Bool (or use (and liveOut (not def))))
(push 1)
(assert (=> succ liveOut))
(assert (not (and (=> use liveIn) (=> (and succ (not liveIn)) def))))
(check-sat)
(pop 1)

; 5. Two distinct loans live on the next edge obey pair compatibility.
(declare-const oldA Bool)
(declare-const oldB Bool)
(declare-const issueA Bool)
(declare-const issueB Bool)
(declare-const nextA Bool)
(declare-const nextB Bool)
(declare-const overlaps Bool)
(declare-const uniqueA Bool)
(declare-const uniqueB Bool)
(define-fun compatible () Bool (or (not overlaps) (not (or uniqueA uniqueB))))
(push 1)
(assert (not (and issueA issueB)))
(assert (and (=> nextA (or oldA issueA)) (=> nextB (or oldB issueB))))
(assert (=> (and oldA oldB) compatible))
(assert (and (=> (and issueA oldB) compatible)
             (=> (and issueB oldA) compatible)))
(assert (and nextA nextB (not compatible)))
(check-sat)
(pop 1)

; Counts below concern one arbitrary logical ownership token.
(declare-const src Int)
(declare-const dst Int)
(declare-const rest Int)
(declare-const retired Int)
(declare-const m Int)
(define-fun partition () Bool
  (and (<= 0 src) (<= 0 dst) (<= 0 rest) (<= 0 retired)
       (= (+ src dst rest retired) 1) (<= 0 m) (<= m src)))

; 6. Transferring m occurrences preserves unique ownership.
(push 1)
(assert partition)
(assert (not (and (<= 0 (- src m)) (<= (+ dst m) 1)
                  (= (+ (- src m) (+ dst m) rest retired) 1))))
(check-sat)
(pop 1)

; 7. Retiring an occurrence cannot retire the same token twice.
(push 1)
(assert partition)
(assert (not (and (<= (+ retired m) 1)
                  (=> (= retired 1) (= m 0))
                  (= (+ (- src m) dst rest (+ retired m)) 1))))
(check-sat)
(pop 1)

; 8. Descendants on opposite sides of the first differing field stay disjoint.
(declare-const common String)
(declare-const suffixA String)
(declare-const suffixB String)
(define-fun leftPath () String (str.++ common "0" suffixA))
(define-fun rightPath () String (str.++ common "1" suffixB))
(push 1)
(assert (or (str.prefixof leftPath rightPath) (str.prefixof rightPath leftPath)))
(check-sat)
(pop 1)
```

#### Shared calls and cleanup in Draft 0.4

This second, independent SMT-LIB block checks four local claims. The first encodes the edge from the last intervening argument write to dispatch for one protecting identity. The backwards-path argument in §11 repeats the same transfer across earlier nodes. The second checks containment for both borrowed children of an address. The third checks every store location across an exchange at one initialized leaf. The fourth tracks one arbitrary datum token through an exchange and into a cleanup worklist. Tree typing and the induction over the cleanup worklist are the paper lemmas of §11.

```smt2
(set-logic ALL)
(define-fun in-at ((u Bool) (d Bool) (out Bool)) Bool
  (or u (and out (not d))))
(declare-const forwarded Bool)
(declare-const freshSharedActual Bool)
(declare-const continuationUses Bool)
(declare-const overlapsWrite Bool)
(define-fun pin () Bool (or forwarded freshSharedActual))
(define-fun atDispatch () Bool (in-at pin false continuationUses))
(define-fun atPriorWrite () Bool (in-at false false atDispatch))
(define-fun writeAllowed () Bool (not (and overlapsWrite atPriorWrite)))
(push 1)
(assert (and pin overlapsWrite writeAllowed))
(check-sat)
(pop 1)

(declare-const footprint String)
(declare-const parentAddr String)
(push 1)
(assert (str.prefixof footprint parentAddr))
(assert (not (and (str.prefixof footprint (str.++ parentAddr "h"))
                  (str.prefixof footprint (str.++ parentAddr "t")))))
(check-sat)
(pop 1)

(declare-datatypes () ((Cell hole (present (payload Int)))))
(declare-const heap (Array Int Cell))
(declare-const dest Int)
(declare-const probe Int)
(declare-const nextPayload Int)
(define-fun installed () (Array Int Cell) (store heap dest (present nextPayload)))
(push 1)
(assert (not (and (= (select installed dest) (present nextPayload))
                  (=> (distinct probe dest)
                      (= (select installed probe) (select heap probe))))))
(check-sat)
(pop 1)

(declare-const oldRoot Int)
(declare-const rhs Int)
(declare-const work Int)
(declare-const elsewhere Int)
(declare-const retired Int)
(define-fun ownsOnce ((root Int) (operand Int) (pending Int)) Bool
  (and (>= root 0) (>= operand 0) (>= pending 0)
       (>= elsewhere 0) (>= retired 0)
       (= (+ root operand pending elsewhere retired) 1)))
(push 1)
(assert (ownsOnce oldRoot rhs work))
(assert (not (ownsOnce rhs 0 (+ work oldRoot))))
(check-sat)
(pop 1)
```

The four queries return `unsat` in Z3 4.13.3. For three negative controls, remove `pin` from dispatch uses, install `hole` instead of the new payload, or omit `oldRoot` from the post-exchange worklist. The respective queries then return `sat`.

<a id="s23"></a>

### 23. LF proofs about Risp programs

The function below has executable type `U32 → U32`. The theorem `inc-at-41` names the function, its input and its expected output. Its proof replays that call.

```lisp
(def inc () ((x U32)) U32 (add x 1))

(lf
  (theorem inc-at-41
    (Returns (core inc) 41 42)
    (by-run inc 41 32))

  (theorem specialize-at-41
    (Pi (f WordFn)
      (Pi (h (Pi (n Word) (Returns f n n)))
        (Returns f 41 41)))
    (lam f (lam h (app h 41)))))
```

In the first theorem, `32` bounds evaluation derivation height (§7). Changing the function body to `(add x 2)` makes replay produce evidence for `43`, so the claim about `42` fails. In the second theorem, `h` is a hypothesis that a given function `f` returns its input on every word. Applying `h` to `41` substitutes `41` for both occurrences of `n` in `Returns f n n`. This derives a conditional theorem about any `f`. The replay for `inc` proves just the one concrete call.

#### Prove a function property for every word

Write the specification beside the function. This theorem says that for every `U32` argument `x`, calling `twice-plus-one` terminates and returns `2*x+1` with 32-bit wrapping arithmetic.

```lisp
(def twice-plus-one () ((x U32)) U32 (add (add x 1) x))

(lf
  (theorem twice-plus-one-law
    (WordAffine (core twice-plus-one) 2 1)
    (by-affine twice-plus-one)))
```

Run `risp check lf/word-property.risp` from the checkout. The checker reads the executable body, computes its input coefficient and constant offset, and compares those with the claim. Changing the literal `1` in the body to `2` makes the same theorem fail with a diagnostic identifying the property the new body establishes. The checked theorem name is available to later declarations in the file. A person or an AI can write either the specification or the implementation, then use the same command to check their agreement. [Runnable proof](../lf/word-property.risp)

The reflected body may contain its single word parameter, word literals, and nested binary `add`. The argument has coefficients `(1,0)`, a constant `k` has `(0,k)`, and addition combines coefficients and offsets modulo 2³². The restricted grammar ensures termination and excludes host effects. Programs with calls, conditionals, or mutable local state require another proof method. For example, `by-run` can check an eligible function at a particular input.

Keep the specification in a separate module when someone else supplies the implementation. The [word contract](../lf/contracts/word-contract.risp) stages the theorem and passes it to `risp prove` together with the path to the implementation. Running the following command from the repository root prints `Proved (output-is-twice-input-plus-one)`.

```sh
target/debug/risp lf/contracts/word-contract.risp
```

The contract has its own LF signature and resolves `core` names against the program's public functions. It must contain at least one theorem. It can declare families and proved lemmas, and an explicit `Pi` binder may express a conditional theorem. A bare `rule` in a contract is rejected because it introduces an assumption. Removing inline proofs or adding assumed rules in the implementation cannot discharge the separate contract. To see the generated LF, run `target/debug/risp lf/contracts/word-contract.risp --emit`. A saved copy can be checked with `risp prove --json PROGRAM CONTRACT.lf` to get the theorem names on success or a structured diagnostic on failure.

#### Prove which data a function requests to write

```lisp
(def save () ((path String) (text String)) Unit (write-file path text))

(lf (theorem save-writes-its-arguments
      (WritesText (file-writer save))
      (by-write-file save)))
```

Run `target/debug/risp lf/contracts/write-text.risp` to check this claim from a separate specification. For all pairs of strings, the function issues one text-write request with the first argument as its destination and the second as its contents. The host determines whether the write succeeds or fails. Under the restricted host, the denied request preserves the protected files. Changing the body to `(write-file text path)` keeps the same effect row and causes the proof to fail. [Writer](../lf/write-text.risp) · [Independent contract](../lf/contracts/write-text.risp) · [Lean semantics](../lf/LFWriteContract.lean)

The protected family `WritesText` takes one `FileWriter`. Its `file-writer` index identifies a public, monomorphic function with two immutable owned `String` parameters and result `Unit`. The proof form checks that its entire body is a single `write-file` on the two resolved parameter bindings in order. Calls through helpers, conditional writes and additional logging fall outside this rule.

#### Prove what a returned writer does

The `writer` function in `examples/factory-io.risp` takes a path, logs `"opening"` and returns a callback. The separate contract module produces this LF theorem to check both stages against the actual definition.

```lisp
(lf
  (theorem writer-logs-then-writes
    (LogsThenWritesCaptured (writer-factory writer))
    (by-writer-factory writer)))
```

```sh
target/debug/risp lf/contracts/writer-factory.risp examples/factory-io.risp
```

For every path, creating the callback issues exactly one `eprint` request with the source's string literal. A successful log returns the callback with that path in its environment. For every supplied text, invoking that same callback issues exactly one `write-file` request with the captured path as destination and the text as contents. A successful write returns `Unit`. Discarding the callback skips the write. A failed log yields no callback. Both the interpreter and compiled I/O model preserve this order, including on host errors. Checking the proof itself performs no program I/O. [Function](../examples/factory-io.risp) · [Runnable contract](../lf/contracts/writer-factory.risp)

The factory must be public and monomorphic, with one immutable owned `String` parameter and result `(Fn (String) Unit)`. The proof rule recognizes a literal stderr log followed by a returned lambda that captures the parameter and directly writes its own string argument there. Renaming either parameter preserves the proof. Swapping path and text, substituting a constant path or logging again at invocation invalidates it. Changing the log literal alone preserves the claim. The host still decides whether each request succeeds. [Host semantics](risp-host-io.md#capturing-a-factory-argument)

#### Specify the destination and contents of a write

`(WritesFile (write-target f) destination contents)` states which single text-write request calling `f` makes, or which request invoking its returned callback makes. The theorem applies to every choice of string arguments. Write the expected destination and contents in a separate contract and use `(by-write f)` to check both against the resolved function. The following example shows the resulting LF syntax.

```lisp
(lf
  (theorem writer-destination-and-text
    (WritesFile (write-target writer) (arg 0) (arg 1))
    (by-write writer)))
```

The expressions `(arg n)`, `(str "literal")` and `(cat a b)` denote a zero-based argument, a string literal and string concatenation. Direct writers number their parameters in declaration order. For a factory, number **all** factory parameters first, then the callback parameters, regardless of which parameters the closure captures. A callback with the same parameter name as an outer binding refers to its own argument under ordinary lexical scoping.

The target's public signature determines which call performs the write. `WritesFile` specifies the two operands of that request. For the original `writer`, retain the `LogsThenWritesCaptured` theorem as well if exactly one stderr request during creation is part of the specification.

For example, `note-writer` takes a directory and a prefix and returns a callback taking a name and text. Its contract specifies the destination as `(cat (arg 0) (cat (str "/") (arg 2)))` and the contents as `(cat (arg 1) (arg 3))`. With factory inputs `"notes"` and `"> "`, a call with `"todo.txt"` and `"buy tea"` requests a write of `"> buy tea"` to `"notes/todo.txt"`. Check it and the direct writer with `target/debug/risp lf/contracts/file-write.risp`. [Functions](../lf/file-write.risp) · [Contracts](../lf/contracts/file-write.risp)

The current proof method accepts public monomorphic functions with immutable owned string parameters. A direct writer returns `Unit` from one `write-file`. A factory returns a string-parameter lambda with the same write body and may issue one literal `eprint` before returning it. Each write operand can use parameters, literals and nested `string-concat`. Within the write body, a `begin` block can name intermediate strings with immutable `let` bindings. The checker expands these local names and compares the resulting expressions, including concatenation order and grouping. The expansion limit is 4096 nodes per expression, counting each argument reference, literal and concatenation as one node. Helper calls, conditional writes and multiple writes are outside this method. The host decides whether the request succeeds. For a factory, a failed creation produces no callback.

#### Declarations and checking

An `(lf decl*)` block can appear anywhere among the top-level forms. All blocks in one file share an ordered proof signature. Reserve the LF grammar words and built-in names inside blocks. Rule and theorem names have their own namespace, distinct from executable globals. A declaration can refer to earlier LF declarations and the built-in signature. Its name must be fresh. A binder scopes over its body and uses capture-avoiding substitution. The symbol `type` is the kind of LF types. LF term binders range over inhabitants of such types.

```text
decl ::= (family F K) | (rule c A) | (theorem c A t)
K    ::= type | (Pi (x A) K)
A,B  ::= F | (F t+) | (Pi (x A) B)
t,u  ::= x | c | n | (lam x t) | (app t u) | (the A t)
       | (core f) | (by-run f n k) | (by-affine f)
       | (file-writer f) | (by-write-file f)
       | (writer-factory f) | (by-writer-factory f)
       | (write-target f) | (by-write f) | (arg t) | (str "literal") | (cat t u)
```

`arg`, `str` and `cat` select constructors in the head position of a list. They remain available as LF variable names in atom position.

Here `F` ranges over family constants including the built-ins, and `n,k` are §2 numerals. A family declaration introduces a fresh opaque family of the well-formed kind `K`. Applying a family consumes one Π binder per index, checking the index and substituting it in the remaining kind until `type` is reached. A rule introduces an object-logic assumption of well-formed type `A`. After opening its leading Π binders, the result must have a user-declared family as its head. A theorem checks its body against a well-formed `A` and then introduces a transparent definition. A derivation using user rules is relative to those rules. Interpreting a new judgment as a fact about Risp also requires a sound interpretation of each of its rules. This use of types to represent judgments follows LF. [Harper, Honsell and Plotkin, *A Framework for Defining Logics*](https://www.lfcs.inf.ed.ac.uk/reports/87/ECS-LFCS-87-23/)

| Form | Checking and computation |
|---|---|
| `(Pi (x A) B)` | Check `A : type`, then check `B : type` under `x : A`. At the kind level, check the codomain kind in that same extended context. |
| `(lam x t)` | Given expected type `Πx:A.B`, check `t : B` under the binder, renaming bound variables as needed. |
| `(app g a)` | Synthesize `g : Πx:A.B` and check `a : A`. The result type is `B[a/x]`. Applying `(lam x t)` to `a` reduces to `t[a/x]`. |
| `(the A t)` | Check `A : type` and `t : A`. The annotation lets the term synthesize `A` and erases during conversion. |

Variables and constants synthesize their declared types. To check a term that synthesizes a type, compare the synthesized and expected types by definitional equality. Normalize checked terms by beta reduction, unfolding earlier theorems and erasing annotations. Compare the resulting forms up to renaming of bound variables. Word numerals compare by their §2 values. LF variables are freely reusable in proofs. Executable ownership and staging obligations are checked on the program by §§3–6 and 13.

#### Evidence about the emitted core

The protected family `WritesFile : Πf:WriteTarget. Πp:WriteExpr. Πt:WriteExpr. type` relates the checked target to the specified destination and contents. The checker derives both expressions from the implementation before comparing the resulting type with the LF claim. LF conversion also permits previously proved, transparent `WriteExpr` definitions in either position.

The protected family `LogsThenWritesCaptured : Πf:WriterFactory. type` relates the callback returned by `f` to the path passed to that particular call. The term `(writer-factory f)` identifies the checked public function. `(by-writer-factory f)` establishes the claim by inspecting both the factory and the body of its returned closure.

The initial built-in signature contains `Word : type` and `WordFn : type`. It also contains `FileWriter : type` and `WritesText : Πf:FileWriter. type`. The families `Returns` and `WordAffine` each have kind `Πf:WordFn. Πx:Word. Πy:Word. type`. An LF numeral synthesizes `Word`. The term `(core f)` synthesizes `WordFn` for a public monomorphic function with one owned `U32` argument and a `U32` result. It denotes that definition's resolved identity **in the current checked module**. For staged code this is the definition reached through the export in `Q`. A proof editor can follow its provenance back to the template by [Editor §22](risp-editor-spec.md#s22).

To type `(by-run f n k)`, check the premises for `(core f)`. Use [Interpreter §19](risp-interpreter-spec.md#s19)'s driver for the word `n` and evaluate the closed call with §7.2's canonical derivation-height bound `k`. A return of the word `m` produces a checked evidence constant of type `Returns (core f) n m`. Its identity records the module, function, input, output and bound. Check this premise when elaborating the evidence. Subsequent LF conversion treats it as an opaque constant. A specified bound that times out fails the premise and gives `StaticError`. Exhausting an implementation resource before deciding the premise gives `Limit(proof)`. A §7 fault on this checked input is an implementation defect under §11. Every check uses the complete current module, including callees.

Malformed proof syntax, duplicate declarations, unresolved names and wrong syntactic binding sorts give `FrontError`. A well-formed term with a wrong type, a rule targeting a protected family or an ineligible public function at `core` gives `StaticError`. The draft interface of [Editor §21](risp-editor-spec.md#s21) admits LF type and term holes at those grammar positions. A proof goal shows its LF context, expected kind or type, and the expanded or emitted definition when available. A goal requiring a future build stays pending. Any open hole yields `Incomplete` for an otherwise well-formed draft before building or replaying evidence. A closed file returns `Ready` only after every declaration has checked.

In `inc-at-41`, changing the claimed output to `43`, setting the replay bound to `0`, or replaying a different declared function with the same body gives `StaticError`. In `specialize-at-41`, replacing `(app h 41)` with `(app h 40)` gives `StaticError` because its type is `Returns f 40 40`.

#### What acceptance establishes

* **Executable safety.** Let `erase(S)` remove the top-level proof blocks. If `prepare(S) = Ready(Q,P)`, preparing `erase(S)` yields the same executable declarations and public map up to fresh names, assuming sufficient resources. [Interpreter §19](risp-interpreter-spec.md#s19) constructs them from precisely that projection. The LF checker only reads them. Theorems §§11 and 16 therefore apply to every accepted executable call.
* **Soundness of a return claim.** Interpret `Returns f n m` as a terminating [Interpreter §19](risp-interpreter-spec.md#s19) call on `n` returning `m`. Erasing the fuel from a successful replay gives a §7 evaluation derivation by induction on its height. Interpret `Πx:A.B` as functions taking every input `a` in the interpretation of `A` to a result in the interpretation of `B[a/x]`. Environment extension validates lambda abstraction, and substitution validates application. With any interpretation satisfying the declared user rules, induction on the proof typing derivation validates the conclusion. For `inc-at-41` the closed replay establishes the claim directly.
* **Checking status.** The checker visits the ordered declarations and checks the explicit proofs. Unfolding earlier theorems terminates by declaration order, and every replay has a finite written bound. After elaboration each replay is an opaque typed constant. LF conversion then uses normalization of the typed λΠ calculus and comparison up to renaming, giving a decision procedure for these explicit proofs with sufficient resources. [Harper, Honsell and Plotkin, *A Framework for Defining Logics*, Appendix A](https://homepages.inf.ed.ac.uk/gdp/publications/Framework_Def_Log.pdf)


#### Mechanized scope

The ordered Lean checker validates each family kind, enforces the user-family head restriction on opaque rules, and checks each theorem against its written type. It resolves transparent theorem references against previously checked declarations. Each accepted proof carries a dependent typing derivation and a simple arity derivation for the same term. Declaration checking preserves the executable eligibility and replay functions in the initial signature. [Ordered declarations](../lf/LFDeclarations.lean)

Parallel β reduction is confluent for all resolved terms. Normal forms are unique, including under binders. For every term with a simple arity derivation, iterated complete development reaches its normal form. For two such terms, the conversion checker used by ordered declarations decides β equality at all sufficiently large budgets. The proof uses de Bruijn renaming and simultaneous capture-avoiding substitution. [Conversion](../lf/LFConversion.lean) · [Normalization and certificate checking](../lf/LFNormalization.lean)

The return theorem assumes a model interpreting dependent products, the three replay builtins and all preceding user rules. It also assumes that successful replay implies the chosen execution observation. The full ordinary Lean evaluator discharges this replay premise. `Risp.LF.FullCore.checked_return` derives a finite returning invocation of the same module and host driver from an accepted LF return proposition. Relating Rust source elaboration and runtime transitions to these Lean judgments for every input remains open. Completeness of the arity elaborator for every extrinsic dependent typing derivation also remains open. [Interpretation and replay](../lf/LFSoundness.lean) · [Replay machine](../fuel-proof/Replay.lean)

For affine reflection, Lean reconstructs a typed expression from the ordinary definition. Whenever the reflected rule supplies `WordAffine (core f) a b`, its certificate proves termination of the public machine call and its result `a*n+b` for every word `n`. The executable LF checker implements the same reflection on its own prepared expression. Differential tests compare their verdicts on real source files. [Reflection and soundness](../lf/LFAffine.lean)

Run `cargo tasks verify-artifacts` from the repository root to repeat the independent Lean comparison. The conformance runner reads actual LF blocks, obtains the ordinary or staged residual and public map from the Rust implementation, and checks the same declarations against the corresponding scalar or I/O semantics in Lean. Its fixtures cover quantified theorems, dependent family indices, transparent expansion, β conversion, protected rules, affine reflection, indexed file-write requests, returned writer callbacks and failed replay. [Conformance runner](../tools/verify/artifact/lf.risp)
