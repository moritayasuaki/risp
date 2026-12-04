# Risp

## Interpreter specification • Draft 0.9

The runtime also implements a text I/O extension with tagged string inputs and results, process streams, files and interrupt polling. [Strings and host I/O](risp-host-io.md)

The interpreter accepts a Risp source module and a separate host call. `prepare` returns the checked residual program and its public names. `invoke` uses that result to execute a call. The runtime transitions, loan rules and staging algorithm are defined in the kernel. [Kernel §5](risp-kernel-spec.md#s5) · [Kernel §7](risp-kernel-spec.md#s7) · [Kernel §15](risp-kernel-spec.md#s15)

For the program in Kernel §23, preparation checks both the executable `inc` and its LF declarations. The host request `invoke(ready, inc, [], [word(41)])` returns `Return(word(42))`. The corresponding proof replay runs on the checked core and public map already produced by preparation. It uses the bound written in the proof. Replaying a call never starts another source preparation. [Kernel §23](risp-kernel-spec.md#s23)

<a id="s19"></a>

### 19. Preparing a source file and invoking a function

The portable interface takes a source file and a separate call request. An implementation can expose it through a library, a command line or a test harness. Its mathematical results are the same. Global visibility for this interface belongs to the source module, independently of the Rust visibility chosen for [Compiler §8](risp-compiler-spec.md#s8).

| Operation | Success | Failure |
|---|---|---|
| `prepare(source)` | `Ready(Q,Public)` containing a checked core module and its source name-to-signature map | `ReadError`, `FrontError`, `StaticError`, or implementation resource limit `Limit(phase)` |
| `prepareDraft(tree)` from [Editor §21](risp-editor-spec.md#s21) | `Ready(Q,Public)` if the completed tree passes the same static and build rules | `Incomplete(goals, diagnostics)` for a well-formed open draft, or the applicable §19 error or resource limit |
| `invoke(ready, f, types, args)` | `Return(value)` on terminating execution | `InterfaceError` on an invalid request. A valid execution can diverge. A resource-bounded runner can report `Limit(runtime)`. |

**Preparation.** Read the whole file by [Kernel §2](risp-kernel-spec.md#s2). Collect its top-level `lf` blocks ([Kernel §23](risp-kernel-spec.md#s23)) in source order. For the remaining forms, select the staged grammar if there is a single `staged` envelope. Mixing that envelope with other executable items is a front-end error. Otherwise parse the sequence as a core program. Resolve all names in the parsed kernel forms, respecting the data-quotation and stage boundaries of [Kernel §§2–3](risp-kernel-spec.md#s2) and [Kernel §13](risp-kernel-spec.md#s13). A reader failure gives `ReadError`. Malformed forms, unresolved names, wrong binding sorts or other failures of D₀/Dₛ membership give `FrontError`. Once inside the structural domain, a missing typing, loan, origin or stage derivation gives `StaticError`. Check every body and generator branch before executing the build. In the staged case construct `Q` by [Kernel §15](risp-kernel-spec.md#s15). The linking theorem provides its core typing derivation. An implementation may recheck it. A failure of that final check on an accepted build indicates an implementation defect. Check all collected LF declarations against this `Q` and its public map before returning `Ready`. A resource limit at any phase is inconclusive and is reported with the phase that exhausted its budget. A diagnostic can include a source span or explanation. The outcome class is portable.

For a core file, `Public` contains exactly its top-level ordinary `def` names. For a staged file it contains exactly the ordinary `def` names in `base` and the written `emit` names. Entries refer to the corresponding checked definitions in `Q`. Views, lifted lambda labels and private generated helpers have no entries. A file can have zero public functions. No spelling is designated as the entry function.

**Call requests.** A request names one public definition, supplies a finite list of explicit ground core type arguments, and provides an ordered sequence of host values. First look up the name, check type-argument arity and bounds, substitute the types and check value arity. Each instantiated parameter payload and the result must belong to the following portable family. Failure of any premise gives `InterfaceError` before running the function.

```text
O ::= Unit | Bool | U32 | Symbol | Datum | Pair O O

Host(Unit)       = unit
Host(Bool)       = boolean(b)
Host(U32)        = word(n)                   where 0 ≤ n < 2³²
Host(Symbol)     = symbol(s)                 where s is a §2 identifier spelling
Host(Datum)      = datum(d)
d                = nil | bool(b) | num(n) | sym(s) | cons(d,d)
Host(Pair A B)   = pair(Host(A),Host(B))
```

These are disjoint mathematical constructors. Datum payloads obey the same scalar restrictions and form finite trees, including improper lists. A host-supplied symbol whose spelling contains a question mark or exclamation mark gives `InterfaceError`, including when nested in a datum. A host supplies a value at each position even for a shared formal. The portable interface exposes no raw address or function pointer. Higher-order behavior can still be observed by writing a source wrapper that applies the function and returns an `O`. Reusing a host representation in two argument positions decodes two independent owned trees with fresh ghost tokens.

**Execution.** The driver creates one fresh initialized temporary owner per decoded argument in a synthetic caller frame. For an owned formal pass that temporary by the ordinary copy-or-move rule at its *ground* payload type. For a shared formal prepare `share` of its temporary and pin it for the call. Dispatch, return, and clean the synthetic frame by [Kernel §7.1](risp-kernel-spec.md#s7-1). Encode the detached result structurally by the inverse of the table. Administrative host transfer conveys the returned value to the host. A source fault for a request satisfying these premises is a violation of conformance.

Formally, if `prepare(s)=Ready(Q,P)` and the interface premises check for `c` with result type `O`, its driver starts in `OK(C₀,O)`. Fresh disjoint roots establish initial ownership and all shared actuals satisfy the shared argument lemma. Preservation and progress ([Kernel §11](risp-kernel-spec.md#s11)) give a nonfaulting finite prefix at every finite step. On return, encoding is total by induction on `O` and on the finite datum tree. [Kernel §16](risp-kernel-spec.md#s16) discharges the extra premise for a staged file.

A bounded observer `invokeₖ` validates the request first, then takes at most `k` elementary runtime steps, including driver cleanup. If the state is final it returns its encoded value, even at zero remaining fuel. Otherwise at zero remaining fuel it yields `Limit(runtime)`. A single exhausted budget gives no divergence verdict. Positive budgets refer to the chosen reference step accounting. Implementations can group administrative steps differently. Portable conformance compares returned values and treats exhaustion as inconclusive. With the ideal unbounded store, a valid request diverges exactly when every finite step budget expires. The numeric budget here counts steps. For comparison, [Kernel §7.2](risp-kernel-spec.md#s7-2) fixes the exact derivation-height convention for LF replay. The host argument and the residual body are children of a single charged call. Grouping cleanup steps or inlining generated helpers in a backend must preserve the LF verdict at each written bound.

<a id="s20"></a>

### 20. Revision conformance and worked derivation

#### A list stays usable after inspection

The following is one complete core file. It includes the three procedures specified in [Standard library §24](risp-standard-library-spec.md#s24). `spine` counts cons cells along the tail, stopping at nil or any other atom. Its arithmetic is the usual wrapping `U32` arithmetic. `inspect-and-keep` inspects its argument twice and finally returns the original tree by ownership.

```lisp
(def is-cons () ((shared r Datum)) Bool
  (match-ref r
    (nil #f) (bool (b) #f) (num (n) #f) (sym (s) #f)
    (cons (h t) #t)))

(def spine () ((shared r Datum)) U32
  (match-ref r
    (nil 0) (bool (b) 0) (num (n) 0) (sym (s) 0)
    (cons (h t) (add 1 (spine (reborrow t))))))

(def inspect-and-keep () ((xs Datum)) (Pair Bool (Pair U32 Datum))
  (begin
    (let yes Bool (is-cons (share xs)))
    (let n U32 (spine (share xs)))
    (pair yes (pair n xs))))

(def singleton-symbol () ((s Symbol)) Datum
  (cons (symbol->datum s) (quote ())))

(def scalar-pair () ((b Bool) (n U32)) Datum
  (cons (bool->datum b) (u32->datum n)))

(def exchange-live () ((mut xs Datum)) Datum
  (begin (borrow r unique xs) (write-ref r (quote ())) (touch r) xs))
```

**Derivation of the predicate.** Its signature is `∀ρ. shrρ Datum → Bool`. At entry `r` is a shared formal of referent type `Datum`. Tag inspection has the single use `g(r)`. The nil, boolean, numeric and symbol branches each derive `#f : Bool`, with only copied payloads added to the last three contexts. In the cons arm extend the handle environment with `h,t : shr Datum` backed by `g(r)`. The literal `#t` checks at `Bool` in that environment. The five result types agree. Every arm leaves the definite-initialization state of outer owners unchanged. The body therefore checks at its declared result. Evaluation on a cons picks the last arm, returns true and preserves the original tree and its token set.

For the outcome on `(quote (apple pear))`, the typing and evaluation derivations meet at the first caller dispatch as follows. The context on the left treats `xs` as an owner. The context on the right is fresh and treats `r` as a shared external formal.

```text
Γ(xs) = Datum        Leaves(xs,Datum) = {xs} ⊆ I
allowed(L,shared,xs)                        Σ(is-cons) = (shr Datum) → Bool
──────────────────────────────────────────────────────────────── ISSUE / CALL
Γ ⊢ (is-cons (share xs)) : Bool     graph = Issue(g₁,xs) ; Dispatch({g₁})

H(r) = shared(gᵣ, ext(r), Datum)    gᵣ backed by g₁ at xs
Γ′;H ⊢ #f : Bool  [four scalar/nil arms in their respective contexts]
Γ′;H[h↦child(r,hd), t↦child(r,tl)] ⊢ #t : Bool
──────────────────────────────────────────────────────────────── MATCH-SHARED
Γ′;H ⊢ (match-ref r …) : Bool
S[addr(r)] = Cons(Sym(apple), Cons(Sym(pear), Nil))
──────────────────────────────────────────────────────────────── TAG / RETURN
(S, call is-cons with r) ⇓ (S, true)        g₁ released at return
```

The last line projects the machine state onto caller-owned roots. The callee’s private activation and scalar temporaries have been discharged. At the caller’s final occurrence of `xs`, `Leaves(xs,Datum)⊆I`, `¬Copy(Datum)` and no live overlapping loan remains. Applying [Kernel §5](risp-kernel-spec.md#s5) MOVE produces the original tree as a detached result component and removes `xs` from `I`.

At the cons arm of `spine`, `reborrow t` is a shared `Datum` actual. Its guard is `g(r)` and its target is the tail child. The global signature of `spine` gives result `U32` and both operands of `add` have that type. Forwarding can repeat recursively without ever moving a node out of the original list.

| Caller point in `inspect-and-keep` | Loan and ownership facts for `xs` |
|---|---|
| Entry | The parameter root holds a complete `Datum`. Its definite leaf is present. |
| Prepare first `share` and dispatch | Issue shared `g₁` and pin it during `is-cons`. Reading the tag preserves each token in `xs`. |
| First return | The detached result is `Bool`. Release `g₁`. The caller still owns the complete list. |
| Second call | Issue `g₂` on the same owner. Recursive tail inspections use this backing loan through the stack of shared formals. After the outer `spine` returns, release `g₂`. |
| Final `xs` in value position | With no live overlapping loan, move the whole datum into the result pair and leave a hole in the parameter root. Scope exit skips the hole. |

**A cleanup prefix.** Invoke `exchange-live` with the host input `datum(cons(sym(a),nil))`. Give the old cons, symbol and nil tokens `c,s,z`, and the newly evaluated nil a fresh token `u`. At EXCHANGE the root becomes `Nilᵘ` and cleanup owns `[Consᶜ(Symˢ(a),Nilᶻ)]`. The next worklists are `[Symˢ(a),Nilᶻ]`, `[Nilᶻ]` and `[]`, retiring `c,s,z` in that order. Throughout these states `r` still denotes the same initialized root containing `Nilᵘ`. Its final `touch` succeeds. After that last use the caller may move the new nil into the result.

#### Borrowing across argument evaluation

Append these two definitions to the file above for a positive aliasing case. Two shared formals may denote exactly the same node.

```lisp
(def both-cons () ((shared a Datum) (shared b Datum)) Bool
  (if (is-cons (reborrow a))
      (is-cons (reborrow b))
      #f))

(def same-list () ((xs Datum)) Bool
  (both-cons (share xs) (share xs)))
```

For a separate negative test, append the following two definitions to the original file. The second argument of `bad-argument` writes the place protected by the first. The dispatch still needs its descriptor. Preparation therefore yields `StaticError`, even if `before` discards its arguments.

```lisp
(def before () ((shared a Datum) (u Unit)) Bool #t)
(def bad-argument () ((mut xs Datum)) Bool
  (before (share xs) (begin (assign-root xs (quote ())) (unit))))
```

The following definition, appended separately to the original file, also yields `StaticError`. The final occurrence of `t` keeps `r`’s loan live across `assign-root`. Replacing `(spine (reborrow t))` with `0` makes this definition well typed, since the tag test then uses the loan for the last time.

```lisp
(def bad-child () ((mut xs Datum)) U32
  (begin
    (borrow r shared xs)
    (match-ref r
      (nil 0) (bool (b) 0) (num (n) 0) (sym (s) 0)
      (cons (h t) (begin (assign-root xs (quote ())) (spine (reborrow t)))))))
```

#### A generated function that borrows at runtime

This is a separate, complete staged file. Its stage-zero computation produces an owned-to-owned function. Its body borrows when executed at stage one.

```lisp
(staged 1
  (base
    (def is-cons () ((shared r Datum)) Bool
      (match-ref r
        (nil #f) (bool (b) #f) (num (n) #f) (sym (s) #f)
        (cons (h t) #t))))
  (emit classify (Datum) (Pair Bool Datum)
    (code ((x Datum)) (Pair Bool Datum)
      (pair (is-cons (share x)) x))))
```

Here `Public = {is-cons, classify}`. The final helper has signature `own Datum → Pair Bool Datum`. Its first operand issues and releases the shared call loan. Its second operand moves `x`. The generated wrapper forwards its one owned argument exactly once. Replacing the helper body with `(pair (is-cons (share x)) (cons x x))` must yield `StaticError` before generation because the second cons operand uses a moved owner.

#### Portable observations

Each row uses §19 with the indicated file, independently supplied inputs and an empty type-argument list. In the table, `oneA` denotes `datum(cons(sym(a),nil))`, `oneApple` denotes `datum(cons(sym(apple),nil))`, and `fruit` denotes `datum(cons(sym(apple),cons(sym(pear),nil)))`. These names refer to host values in the test description.

| File or modification | Operation | Expected result |
|---|---|---|
| Original core | `inspect-and-keep(fruit)` | `Return(pair(boolean(true), pair(word(2), fruit)))` |
| Original core | `is-cons(datum(nil))` and `spine(datum(cons(num(9),sym(end))))` | `Return(boolean(false))` and `Return(word(1))` |
| Original core | `singleton-symbol(symbol(apple))` | `Return(oneApple)` |
| Original core | `scalar-pair(boolean(true),word(7))` | `Return(datum(cons(bool(true),num(7))))` |
| Original core | `exchange-live(oneA)` | `Return(datum(nil))` with the prefix trace above |
| Positive alias definitions | `same-list(oneA)` | `Return(boolean(true))` |
| Original + `before` and `bad-argument` | `prepare` | `StaticError` at a conflicting write |
| Original + `bad-child` | `prepare` | `StaticError` at a conflicting write |
| Original + edited `bad-child` with last expression `0` | Invoke it on `oneA` | `Return(word(0))` |
| Original + `(def escape () ((shared r Datum)) Datum (load r))` | `prepare` | `StaticError` because `Datum` lacks `Copy` |
| Original + `(def escape () ((shared r Datum)) Datum r)` | `prepare` | `FrontError` at a reference in owner position |
| Original core | `singleton-symbol(oneApple)` or an unknown public name | `InterfaceError` |
| Original core | `invoke₀` on a valid call to `is-cons` | `Limit(runtime)` |
| Staged file | `classify(oneA)` | `Return(pair(boolean(true),oneA))` |
| Staged file | Request any generated private helper by name | `InterfaceError` |
| Staged file with doubled `x` | `prepare` | `StaticError` |
| Source containing just an unmatched left parenthesis | `prepare` | `ReadError` |

#### Generic shared parameters and validation

The separate definition `(def read-copy ((T Copy)) ((shared r T)) T (load r))` can be invoked with type arguments `[U32]` and input `word(17)`. It returns `word(17)`. With type arguments `[Datum]` the public request yields `InterfaceError` at bound checking. Removing `Copy` from the definition yields `StaticError` when checking the body, independently of the calls anyone might make.

A focused source checker and evaluator exercised 36 assertions covering the examples and mutations, including shared formals aliasing, forwarding a child, inspecting scalar payloads, wrong argument modes, escaping a reference, the generic bound, private helper visibility and the exchange trace. The staged fixture used here checks the written template and independently checks its linked residual. The following finite family states the larger execution check reproducibly.

```text
A₀ = {Nil, Num(7), DBool(false), Sym(x)}
Aₙ₊₁ = A₀ ∪ {Cons(l,r) | l ∈ Aₙ and r ∈ Aₙ}
len(Cons(l,r)) = 1 + len(r)       len(atom) = 0
```

There are 404 trees in `A₂`. For each tree `d`, execution of `inspect-and-keep` returned `(isCons(d),(len(d),d))`, `exchange-live` returned nil, and the staged `classify` returned `(isCons(d),d)`. Here `isCons(d)` tests the outer tag. These 1,212 observations include improper tails and nested heads. The evaluator checked the ownership-token partition at return and checked the replacement root throughout cleanup. The unbounded source-level results are the inductive arguments in [Kernel §11](risp-kernel-spec.md#s11) and [Kernel §16](risp-kernel-spec.md#s16).

#### Kernel syntax conformance

Each fragment below replaces `BODY` in the complete file `(def run () () T BODY)`, using the indicated result type `T`. No other global is declared. Each outcome follows from the reader, binding and invocation rules in [Kernel §§2–4](risp-kernel-spec.md#s2) and §19.

| `T` | `BODY` | Expected observation |
|---|---|---|
| `Unit` | `(if #f (unit) (unit))` | `Return(unit)` |
| `Unit` | `(when #t (unit))` | `FrontError` at unresolved `when` |
| `Bool` | `(and #t #f)` or `(or #f #t)` | `FrontError` at the unresolved call head |
| `Datum` | `'apple` or `(quote ('apple))` | `ReadError` at the apostrophe |
| `Bool` | `(ready?)` | `ReadError` at the call head |
| `Datum` | `(quote ready?)` or `(quote (ok save!))` | `ReadError` inside the datum |
| `Symbol` | `(symbol save!)` | `ReadError` at the symbol operand |
| `Datum` | `(quote ready)` | `Return(datum(sym(ready)))` |
| `Datum` | `(quote (when and or persist))` | A four-element datum containing those symbols |
| `Datum` | `(quote (quote x))` | A two-element datum containing the symbols `quote` and `x` |

The definition `(def ready? () () Bool #t)` also gives `ReadError`. With the name `ready`, the definition prepares and a call with no arguments returns `Return(boolean(true))`.

For a staged example, `(staged 1 (base) (emit seven () U32 (code () U32 (splice () U32 (lift U32 7)))))` prepares successfully, and calling `seven` yields `Return(word(7))`. Replacing the splice expression with `(persist U32 7)` in that file gives `FrontError`. A name introduced by an ordinary function definition still resolves normally. For example, adding `(def when () ((b Bool) (x U32)) U32 x)` to a module makes `(when #f 7)` an ordinary call returning `7`.

The migration from Draft 0.4 to Draft 0.5 compared 38 programs read with the earlier abbreviation rules against their explicit kernel listings. All 38 pairs produced the same syntax trees. Twenty additional checks exercised the kernel reader, conditional execution, ordinary call resolution, quoted data, conditional moves, and explicit scalar lifting.
