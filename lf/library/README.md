# Prove a theorem in Risp

The library gives you constructive logic and equality over abstract sorts. Write [proofs directly in Risp](#write-proofs-in-risp) using [tactics](#prove-it-with-tactics) or [explicit proof terms](#write-a-proof). Risp checks the resulting term with its [native LF checker](../../interpreter/src/lf.rs). You can work entirely with abstract propositions and functions, without Lean or a program to verify.

To quantify over types at different levels or define [universe-polymorphic datatypes](#universe-polymorphic-datatypes), use the [universe hierarchy and polymorphism](#universe-hierarchy-and-polymorphism) mode. Its dependent type checker is written in Risp.

Use [contextual staging](#contextual-staging) to compose open code. It supports [dependent contextual types](#dependent-contextual-types), [multiple abstract contexts](#multiple-abstract-contexts), [nested phases with terminating generators](#nested-phases-and-termination) and [runtime proof erasure](#runtime-proof-erasure).

For native LF proofs that compute universe levels, project fields or reduce folds, see [proof-producing staged rewriting](#proof-producing-staged-rewriting).

[Quotients and classical reasoning](#quotients-and-classical-reasoning) and [extensionality and choice](#extensionality-and-classical-choice) are independent proof libraries. Their lemmas expose the required hypotheses explicitly.

To check a public function against an independent specification, see [program contracts](#program-contracts).

## Write proofs in Risp

The [left inverse example](examples/left-inverse.risp) proves that a function with a left inverse is injective. It then specializes that theorem to an involution. Both statements and their tactics are ordinary Risp data in one file. Run it from the repository root.

```sh
target/debug/risp lf/library/examples/left-inverse.risp
target/debug/risp test lf/library/tests/inline.risp
```

To write your own proof, save the following definition in `my-proof.risp` at the repository root. The theorem takes a proposition `p` and a proof `hp` of `p`, then returns that proof.

```risp
(def theorems () ((theorem (Fn (Symbol Datum Datum Datum) (Result Datum)))) (List (Result Datum))
  (list (Result Datum)
    (invoke theorem (symbol keep-proof)
      (quote ((p Prop) (hp (Holds p))))
      (quote (Holds p))
      (quote ((intro p hp) (exact hp))))))
```

Add the following forms in the same file, then run `target/debug/risp my-proof.risp`. The path passed to `stage-theorems` names the module exporting `theorems`. Update it if you rename the file.

```scheme
(import "lf/library/stage.risp" stage-theorems)
(import "lf/library/proof.risp" proof-source)
(export theorems main)

(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok file (stage-theorems "my-proof.risp"))
    (let-ok checked (proof-source (list (Pair String Json) file) #f #f))
    (ok (print "Proof checked"))))
```

Each `invoke` supplies a theorem name, an ordered list of binders, the goal and the tactic steps. The [CMTT constructor](staged/constructors.risp) uses a `box` and a named substitution with `clo` to wrap the goal in `Pi` binders and the steps in `by`. To reuse earlier proofs, import their `theorems` function under an alias and append a declaration with `list-push`, as in [the identity example](tests/inline.risp).

[stage-theorems](stage.risp) specializes the constructor with the [CMTT evaluator](../../stdlib/cmtt.risp), imports the client and calls `theorems` with that constructor. Only load trusted Risp programs. Running `risp check` on the Risp file alone checks the program's types. Run its `main` to verify the proofs.

### How CMTT generates proof code

The public `stage-*` functions and the `stage-rw` tactic use [executable CMTT](../../stdlib/cmtt.risp). The library checks typed boxes and evaluates their generators in Risp. It passes ordinary definitions to the existing Risp binary for checking and execution. Native staging is used only as a reference in the [phase comparisons](tests/phase_parity.risp) and [direct code comparisons](tests/direct_context.risp). Native LF remains the verifier for LF proofs.

The constructor and fixture modules export a `templates` function returning quoted CMTT data. The [loader](stage.risp) supplies a fixed import of the ordinary binder functions. Only the generated runtime code can call those functions. CMTT checks that import in every template, including unused branches. The [constructor tests](tests/cmtt_proofs.risp) compare the declaration trees before tactic expansion and check the scope of runtime imports.

Run the proof scripts from the checkout root with `RISP` pointing to the existing binary. Generation takes place in memory. The [generator budget](#nested-phases-and-termination) applies to evaluation of CMTT syntax. Client functions that produce declarations and ordinary runtime helpers remain trusted Risp code.

### How the library represents declarations

1. Write binders, goals and proof steps as quoted Risp `Datum` values. The [adapter](staged/datum.risp) decodes the interpreter's result into a [syntax tree](tree.risp) using Risp's `Json` type. A string represents one token and an array represents a list. For example, `(Holds p)` becomes `["Holds", "p"]`.
2. Each staged module returns a `(Pair String Json)` containing its diagnostic name and one complete block. The [expander](tactic/expand.risp) elaborates datatypes and replaces tactics with proof terms. Rule checks, modular checking, replay and dependency audits operate directly on trees.
3. The [native interface](native.risp) encodes the blocks as LF text when it submits them to `risp check`. To send a checked proof to a separate invocation of the native checker, use [`emit-lf`](#export-a-native-proof). The [universe checker](universe/library.risp) consumes trees directly in Risp.

## The native proof foundation

For a pure Risp check of already expanded LF blocks, import `cmtt-verify-lf-restricted` from [the CMTT standard library](../../stdlib/cmtt.risp). It takes a `(List Json)` and checks the declarations in process without emitting LF text. Use `cmtt-prepare-restricted` for a closed executable program with inline proofs. The [supported fragment and limits](../../stdlib/cmtt/README.md#restricted-in-process-checking) differ from the native checker. Both paths accept assumptions declared by `rule` in user families. The strict proof-library policy and native verification below remain separate.

[foundation.risp](foundation.risp) imports the six Risp modules in the [lemma table](#find-a-lemma). Its 31 definitions and proofs are Risp data. The foundation, [standard library](#standard-proof-library), [optional axioms](#explicit-native-postulates), [examples](examples) and [test fixtures](tests/fixtures) all use `.risp` modules. The checker receives LF in memory.

Modules with explicit proof terms accept a `define` function. For example, [core.risp](core.risp) constructs the identity proof as follows.

```scheme
(invoke define (symbol imp-id)
  (quote ((p Prop) (hp (Holds p))))
  (quote (Holds p))
  (quote hp))
```

The [CMTT constructor](staged/constructors.risp) wraps the goal in a `Pi` and the body in a `lam` for each binder, starting with the innermost. The result above has type `(Pi (p Prop) (Pi (hp (Holds p)) (Holds p)))` and proof `(lam p (lam hp hp))`. Remaining binders can stay in the goal when the proof term is a partially applied function. See `iff-forward` and `via` in [logic.risp](logic.risp).

[stage-foundation](stage.risp) passes the CMTT-generated definition constructor to the imported `foundation` function. It returns the ordered modules and a separate list of rule blocks for strict checking. Staging constructs terms. The native LF checker verifies them. To verify and inspect just the default foundation, pass an empty list of user modules.

```sh
target/debug/risp - <<'RISP'
(import "lf/library/proof.risp" proof-audit)
(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok report (proof-audit (list (Pair String Json)) #f #f))
    (let-ok deps (from-checked (json-get report "eq-congr2") "missing eq-congr2"))
    (ok (print (json-stringify deps)))))
RISP
target/debug/risp test lf/library/tests/foundation.risp
```

The audit of `eq-congr2` reports `Eq`, `eq-refl` and `eq-subst`. The [foundation tests](tests/foundation.risp) also check that a client cannot introduce a rule by importing the primitive declarations. For examples of the staged library in use, run the [logic proofs](examples/logic.risp) and [equality proofs](examples/left-inverse.risp).

```sh
target/debug/risp lf/library/examples/logic.risp
target/debug/risp lf/library/examples/left-inverse.risp
```

## Import a proof library

Import functions from [standard.risp](standard.risp) and [axioms.risp](axioms.risp) to load staged declarations. Each function returns a `Result` containing one named block or an ordered list. This client checks the option library and the classical lemmas with the small signature. Excluded middle stays an explicit hypothesis.

```sh
target/debug/risp - <<'RISP'
(import "lf/library/standard.risp" standard-module)
(import "lf/library/axioms.risp" classical)
(import "lf/library/proof.risp" check-proofs)

(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok option (standard-module "option"))
    (let-ok logic (classical))
    (check-proofs (list (Pair String Json) option logic))))
RISP
```

To reuse modules that export `declarations` and `proof`, import `proof` under a descriptive name. Calling it stages the declarations in that module without running its `main`. This client checks the [addition example](examples/nat.risp) followed by the [vector example](examples/vector.risp), which uses its definition of `Nat`.

```sh
target/debug/risp - <<'RISP'
(import "lf/library/examples/nat.risp" (proof as addition))
(import "lf/library/examples/vector.risp" (proof as vectors))
(import "lf/library/proof.risp" check-proofs)

(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok nat (addition))
    (let-ok vec (vectors))
    (check-proofs (list (Pair String Json) nat vec))))
RISP
```

A successful check returns `Unit`. Supply each dependency once, before the proofs that use it. To combine lists of staged modules, use `append-files` from [sources.risp](sources.risp) as in [compile.risp](examples/compile.risp).

**Migrating a client.** Change the type of each named module to `(Pair String Json)`. Replace a `staged-source` producer that prints LF with a `theorems` or `declarations` function and the matching loader below. Pass the list of named modules directly to `proof-source` or `proof-audit`. Use the checked blocks from `proof-source` for replay. The name identifies the module in diagnostics and grants no authority.

Use `import` for Risp modules. For existing plain LF files, `source` parses a file containing exactly one block. `read-sources` accepts an ordered list of paths and preserves all blocks in each file. Both parse the text once, when loading the file.

| Import | Function | Result on success |
| --- | --- | --- |
| [sources.risp](sources.risp) | `(source path)`, `(read-sources paths)` | One named block or an ordered list of named blocks |
| [standard.risp](standard.risp) | `(standard-module "option")`, `(standard-modules (list String "nat" "order"))` | One staged standard module or an ordered list |
| [axioms.risp](axioms.risp) | `(classical)`, `(universe-classical)`, `(assume-classical)` | A native theorem module, a universe theorem module or an explicit native postulate signature |
| [proof.risp](proof.risp) | `(check-proofs files)`, `(check-standard files)` | `Unit` with the small or standard signature. Both allow [generated datatype rules](#datatype-foundation). |
| [proof.risp](proof.risp) | `(proof-source files standard modular)` | Strictly checked blocks as `(List Json)` with tactics expanded |
| [proof.risp](proof.risp) | `(proof-audit files standard modular)` | A JSON object of transitive rule dependencies after strict checking |
| [proof.risp](proof.risp) | `(check-modular files)`, `(replay-proofs blocks standard)` | `Unit` after [modular verification](#modular-checking-and-replay) |
| [universe/library.risp](universe/library.risp) | `(check-universes files)`, `(universe-source files)`, `(universe-audit files)`, `(replay-universes block)` | `Unit`, one checked `Json` block, a JSON report, or `Unit` after replay |

All these functions return a `Result`. Use `let-ok` to propagate errors. The first Boolean selects the [standard library](#standard-proof-library) and the second selects modular checking. Use `#f #f` for strict checking of the small signature in one invocation. The native checker and staged generators use `target/debug/risp` by default. Set `RISP` to select another existing interpreter.

## Stage and reuse proofs

To write a library module, export a function returning `(List (Result Datum))`. The loaders in [stage.risp](stage.risp) import that function from a trusted module path and pass it the indicated constructors. Each returns a named block for subsequent checking.

| Loader | Export and arguments | Accepted declarations | Example |
| --- | --- | --- | --- |
| `stage-theorems` | `theorems theorem` | Native theorems | [Left inverse](examples/left-inverse.risp) |
| `stage-definitions` | `declarations define theorem` | Explicit terms and tactic proofs | [Booleans](std/bool.risp) |
| `stage-inductives` | `declarations define theorem` | Native theorems and `inductive` declarations | [Option](std/option.risp) |
| `stage-datatypes` | `declarations define theorem` | Native theorems, structures, inductives and mutual blocks | [Mutual recursion](examples/mutual.risp) |
| `stage-universes` | `declarations universe` | Universe theorems, structures and inductives | [Indexed vectors](examples/universe-vector.risp) |
| `stage-signature` | `declarations rule` | Native rules only | [Excluded middle](axioms/postulates/classical.risp) |

Staging checks the shape of declarations. It does not verify proofs or authorize rules. In particular, the verification functions in [proof.risp](proof.risp) reject a signature passed as an extra input. See [explicit native postulates](#explicit-native-postulates) for checking a theorem relative to an assumption.

The [example client](examples/imports.risp) imports the `classical` library and the [double-negation proofs](examples/staged-logic.risp). The two instances share one tactic script. Each supplies a quoted goal for a conjunction or a disjunction. Calling `instances` stages both theorems through `stage-theorems`. Both still require a proof of excluded middle.

```sh
target/debug/risp lf/library/examples/imports.risp
target/debug/risp test lf/library/tests/imports.risp
```

To package a list of named blocks, call `(stage-library files)` from [stage.risp](stage.risp). It returns an ordinary Risp module as text. Its exported `proofs` function reconstructs the trees with Risp constructors and returns a `(List (Pair String Json))`. The consumer needs no access to the original files. To inspect the [CMTT program](staged/bundle.risp) before specialization, call `(library-template files)` and unwrap its `Result String`. It shows a `contextual` module with one box per block. The output of `stage-library` is self-contained and exports only `proofs`. Bundling grants no rules and performs no proof verification.

The [bundle example](examples/bundle.risp) prints such a module. Save it in a fresh directory and import it into a second client. The client can append its own declarations before calling `proof-audit`.

```sh
dir=$(mktemp -d)
target/debug/risp lf/library/examples/bundle.risp > "$dir/logic.risp"
target/debug/risp - <<RISP
(import "$dir/logic.risp" (proofs as logic))
(import "lf/library/proof.risp" proof-audit)
(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok report (proof-audit (logic) #f #f))
    (let-ok rules (from-checked (json-get report "dne-And") "missing lemma"))
    (ok (print (json-stringify rules)))))
RISP
```

For the full library suite run `target/debug/risp test lf/library/tests`. [PathWard's compiled lookup theorem](#pathward-compiled-lookup) combines the [compiler contract](#pathward-compiler-contract), [lookup soundness](#pathward-lookup-soundness) and [lookup completeness](#pathward-lookup-completeness).

### Writing test inputs

For proofs that other modules should reuse, use the loaders above. To test the checker itself, including malformed declarations, define a zero-argument function returning quoted `Datum` in the test module. The [test helpers](tests/fixtures.risp) import that function by name and run a [CMTT constructor](staged/fixtures.risp) with the selected Risp binary.

- `stage-native-input` and `stage-universes-input` wrap a list of declarations in the corresponding block and return it as a `Result Json`. See the [reflexivity tests](tests/phase1.risp) and [universe tests](tests/phase7.risp).
- `stage-input` returns one expression as a `Result Json`. Use `stage-terms` for a list of trees or `stage-table` for named trees. The [rewrite tests](tests/staged_engine.risp) pass these trees directly to the tactic engine. A staged rewrite plan constructs each equation type with Risp constructors and takes a `Json` goal.
- `replace-term` takes a quoted pair of terms and requires exactly one matching subtree. The [lookup tests](tests/phase4.risp) use this to change a claim while preserving the proof.

Load a fixture with `let-ok` before checking for an expected rejection. A failure to stage the fixture must fail the test. Only the checker under test can establish the expected diagnostic. The fixture helpers grant no rules or axioms.

## Write a proof

To prove that `p ∧ True` is equivalent to `p` for every proposition `p`, supply the following term to `define` in a [staged module](#stage-and-reuse-proofs).

```scheme
(invoke define (symbol and-true)
  (quote ((p Prop)))
  (quote (Holds (app (app Iff (app (app And p) True)) p)))
  (quote
    (app (app (app (app iff-intro (app (app And p) True)) p)
      (app (app and-left p) True))
      (lam hp (app (app (app (app and-intro p) True) hp) true-intro)))))
```

The constructor adds the binder to both the statement and the proof. Here is the LF block the checker receives.

```lisp
(lf
  (theorem and-true
    (Pi (p Prop) (Holds (app (app Iff (app (app And p) True)) p)))
    (lam p
      (app (app (app (app iff-intro (app (app And p) True)) p)
        (app (app and-left p) True))
        (lam hp (app (app (app (app and-intro p) True) hp) true-intro))))))
```

To see a failed proof, change `and-left` to `and-right`. That would give a proof of `True` where the theorem needs a proof of `p`.

Read the proof from the outside in.

1. `Pi` quantifies over a proposition. `lam p` introduces it in the proof. `Holds p` is the LF type of a proof of `p`.
2. `iff-intro` needs both implications. LF applies one argument at a time, so `(app (app And p) True)` means `And p True`.
3. For the forward direction, `and-left p True` takes a proof of the conjunction and returns its first component.
4. For the reverse direction, `lam hp` assumes a proof of `p`. Pair it with `true-intro` using `and-intro`.

## Prove it with tactics

In the [Risp template](#write-proofs-in-risp), replace the `keep-proof` invocation with this tactic proof of the same equivalence.

```scheme
(invoke theorem (symbol and-true)
  (quote ((p Prop)))
  (quote (Holds (app (app Iff (app (app And p) True)) p)))
  (quote ((intro p)
          (apply iff-intro)
            (intro both)
            (apply and-left _ True)
            (exact both)
            (intro hp)
            (apply and-intro)
              (exact hp)
              (exact true-intro))))
```

Staging wraps the steps in `by`. The tactic expander receives the following declaration.

```lisp
(lf
  (theorem and-true
    (Pi (p Prop) (Holds (app (app Iff (app (app And p) True)) p)))
    (by
      (intro p)
      (apply iff-intro)
        ;; Forward direction
        (intro both)
        (apply and-left _ True)
        (exact both)
        ;; Reverse direction
        (intro hp)
        (apply and-intro)
          (exact hp)
          (exact true-intro))))
```

| Tactic | Effect on the current goal |
| --- | --- |
| `(intro p h)` | Introduce one fresh name per leading `Pi`. Later types use the new names. |
| `(apply lemma arg ...)` | Match the conclusion of an earlier lemma, primitive rule or local hypothesis against the goal. Give positional arguments when needed. A missing argument or `_` asks for inference. Each argument still missing becomes a subgoal in declaration order. |
| `(apply (mp lemma arg ...))` | Use a proof of `P ↔ Q` to reduce goal `Q` to `P`. Use `(apply (mpr lemma arg ...))` to reduce `P` to `Q`. Supply parameters that the goal does not determine. |
| `(constructor)` | Apply the introduction rule for `And`, `Iff`, `Imp`, `Forall` or `True`. An equivalence opens the forward and reverse implications in order. |
| `(exact term)` | Close the current goal with one ordinary LF term, such as `hp` or `(app inverse x)`. The native checker verifies its type in the completed proof. |
| `(have h P)` | Prove `(Holds P)` first, then resume the original `Holds` goal with the fresh local proof `h`. |
| `(have h from (apps lemma x y))` | Give a fully applied named proof and infer the proposition for the fresh local proof `h`. |
| `(mp h lemma arg ...)` | Given `h` proving `P` and a lemma proving `P ↔ Q`, replace `h` with a proof of `Q`. Use `mpr` for the reverse direction. |
| `(specialize h x ...)` | Apply a local proof to explicit arguments. For a `List-all` proof, supply an element and its membership proof. |
| `(exists x)` | Supply a witness for `Exists`. For `List-some`, prove membership first and the predicate second. |
| `(obtain h)` | Open a local proof of `Exists`, `List-some`, `And` or `Or`. Use `intro` for the evidence in each resulting branch. |
| `(rcases h (r member (hp hq)))` | Destructure a bounded witness and its conjunction in one step. Patterns can nest `And`, `Exists` and `List-some`. Use `_` to ignore a field. |
| `(rfl)` | Prove an equality or equivalence when LF conversion identifies the two sides. |
| `(rw h (rev k))` | Rewrite the current `Holds` goal forward by equality `h`, then backward by `k`. Use `(rfl)` to finish a reflexive goal. |
| `(rw-at h e (rev k))` | Rewrite the local proof `h` forward by `e`, then backward by `k`. The new type of `h` is local to this branch. |
| `(cases x)` | Open one goal per constructor of the introduced value `x`. Introduce its fields in order. Cases do not include induction hypotheses. |
| `(by-cases b)` | Split on a Boolean expression with the standard signature. Introduce the equation `b = Bool-true` in the first branch and `b = Bool-false` in the second. |
| `(simp f h)` | Unfold definition `f`, simplify with equality `h`, and try to close the resulting proposition. With no arguments, use the built-in simplifications. |
| `(tauto)` | Construct a propositional proof from the current goal and local `Holds` hypotheses. |
| `(induction n)` | Prove a `Holds` goal by cases on an introduced value. For an indexed family the tactic also abstracts the index variables. |
| `(induction t Q ...)` | Give a predicate for every other type involved in a [simultaneous induction](#mutual-and-nested-recursion). Each recursive field contributes a hypothesis for its own type. |

Finish each subgoal before moving to the next one. Indentation is for readability. Removing the last `exact` reports the outstanding goal. Adding a step after the proof finishes reports that no goals remain.

The [specialization tactics](tactic/specialize.risp) work inside a `Holds` goal and change only the current branch. For `mp` and `mpr`, arguments left out or written as `_` are inferred by matching the source proposition against the local hypothesis. Supply any remaining parameters explicitly. For instance, `(mp member List-mem-cons)` changes a proof of membership in a nonempty list into a disjunction of head equality and tail membership. Use `(obtain member)` to split the cases.

Use `(specialize h x)` to instantiate a `Forall` proof or `(specialize h hp)` to discharge the premise of an `Imp` proof. An LF `Pi` proof takes all its arguments in declaration order and must end in `Holds`. To preserve the original proof, give the result a fresh name with `(have hx from (app h x))` for a unary `Pi` or `(have hx from (apps forall-elim A P h x))` for `Forall`.

The [witness tactics](tactic/witness.risp) use the standard quantifiers from the standard signature and the bounded existential from [search.risp](std/search.risp). For `Exists`, use `(obtain h) (intro x hx)`. For `List-some`, use `(obtain h) (intro x member hx)`. For a conjunction, introduce both proofs together. For a disjunction, introduce one proof per branch. Each witness stays in the scope of its elimination proof.

[Nested patterns](tactic/rcases.risp) expand into `obtain` and `intro` steps. Each pattern must match the proposition at that position. For example, `(rcases found (row member (pathEq (targetEq _))))` extracts a publication, its membership and two equalities from [lookup soundness](#pathward-lookup-soundness). It leaves the canonicality proof unnamed. Use `obtain` for disjunctions.

The [tauto tactic](tactic/tauto.risp) can split conjunctions, use both directions of equivalences, chain implications and introduce logical connectives. For example, after introducing a proof of `p ↔ r`, it proves `(p ∧ q) ↔ (q ∧ r)`. It can prove a disjunction by proving either side. It does not split disjunctive hypotheses, assume excluded middle or solve arithmetic. When search fails, the goal is still unproved.

In the [left inverse proof](examples/left-inverse.risp), `(apply eq-trans _ _ (app g (app f x)))` matches the goal `x = y`. Risp infers the sort and endpoints. The explicit argument supplies the intermediate value `g(f(x))`. This creates two goals, `x = g(f(x))` and `g(f(x)) = y`. The first follows by `eq-symm` and the hypothesis at `x`. The second uses another transitivity step and congruence. In `(apply eq-congr B)`, the explicit `B` gives the domain of `g`.

The [tactic implementation](tactic/proof.risp) builds ordinary `lam` and `app` terms. In theorem statements, bodies and tactic arguments, the [expander](tactic/expand.risp) turns `(apps f x y)` into `(app (app f x) y)`. Further arguments associate to the left. The matcher and rewriter use these application trees directly.

The [matcher](tactic/match.risp) compares syntax trees. Use `intro` to expose an atomic goal before `apply`. Applied lemmas must have distinct parameter names. The induction tactic substitutes each constructor into the goal. General matching does not unfold definitions or solve higher-order equations. Use `exact` with an explicit LF term when you need the native checker's conversion rules.

The [rewriter](tactic/rewrite.risp) selects the first matching instance that changes the goal or named hypothesis, then rewrites identical free occurrences. It reconstructs the original proof with equality substitution. Supply arguments that the matched side cannot determine, as in `(rw (lemma _ y))` or `(rw (rev lemma x))`. Both `rw` and `rw-at` require a `Holds` goal. The latter transports the existing evidence to the new proposition.

The [simplifier](tactic/simp.risp) unfolds named definitions in order, reduces lambda applications, and repeats equality rewrites including fold and projection equations. It rejects cycles and stops with an error at 48 rewrites. The [logical simplifier](tactic/decide.risp) builds proofs using constructor laws and the connectives `True`, `False`, `Not`, `And`, `Or`, `Imp` and `Iff`. Distinct variable names alone never establish inequality. If the simplified goal matches a local hypothesis, `simp` uses it. Otherwise an unresolved goal that changed is left for the next tactic. An unchanged, unresolved goal reports an error.

### Export a native proof

`proof-source` returns the checked blocks, including the foundation and all dependencies. To check the complete proof again with the standalone `risp check` command, use `emit-lf` from [native.risp](native.risp) to encode these blocks for the checker. Encoding alone does not verify a proof.

```sh
set -o pipefail
target/debug/risp - <<'RISP' | target/debug/risp check --json -
(import "lf/library/examples/left-inverse.risp" injectivity)
(import "lf/library/proof.risp" proof-source)
(import "lf/library/native.risp" emit-lf)
(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok file (injectivity))
    (let-ok blocks (proof-source (list (Pair String Json) file) #f #f))
    (let-ok text (emit-lf blocks))
    (ok (print text))))
RISP
```

## Structures and inductive types

A point has two natural number fields. To declare it in Risp, put `(ok (quote (inductive Nat (zero) (succ Nat))))` and `(ok (quote (structure Point (x Nat) (y Nat))))` in your `declarations` list. Follow them with a theorem and use `stage-datatypes` as in the [record example](examples/records.risp).

The resulting block below states that the first coordinate of a newly constructed point is its first argument.

```lisp
(lf
  (inductive Nat (zero) (succ Nat))
  (structure Point (x Nat) (y Nat))

  (theorem first-coordinate
    (Pi (a (El Nat)) (Pi (b (El Nat))
      (Holds (app (app (app Eq Nat)
        (app Point-x (app (app Point-mk a) b))) a))))
    (by
      (intro a b)
      (apply Point-x-mk))))
```

The [record example](examples/records.risp) defines `(structure Product (params A B) (first A) (second B))` and proves that records with equal fields are equal. The [tree example](examples/tree.risp) defines `(inductive Tree (params A) (leaf A) (node Tree Tree))` and proves that rebuilding a tree preserves it. Sort parameters come first in generated operations. In field declarations write `(Tree Nat)`. In LF terms write `(app Tree Nat)`, and use `(El (app Tree Nat))` for the type of its elements.

| Declaration | Generated names | How to use them |
| --- | --- | --- |
| `structure Point` | `Point-mk`, `Point-x`, `Point-y` | Construct a point and select its fields. |
| | `Point-x-mk`, `Point-y-mk`, `Point-eta` | Prove the projection equations and that rebuilding a point from its projections gives the original. |
| `inductive Nat` | `Nat-zero`, `Nat-succ`, `Nat-ind` | Construct natural numbers and prove a property by induction. |
| | `Nat-fold`, `Nat-fold-zero`, `Nat-fold-succ` | Supply a result sort, a base value and a step function. Use the equations to reason about each constructor. |

The [addition proof](examples/nat.risp) defines `plus x y` by folding over `x` with base `y` and step `Nat-succ`. To prove `n + 0 = n`, `(induction n)` opens the zero case followed by the successor case. In the second case `(intro k ih)` gives the predecessor and the hypothesis `k + 0 = k`. Congruence lifts that equality through `Nat-succ`.

Cases follow constructor order. Introduce the constructor arguments first, then one hypothesis per recursive field from left to right. For a binary tree node this gives `(intro left right ih-left ih-right)`. The tactic abstracts the current goal over the selected value and keeps the other hypotheses fixed.

```sh
target/debug/risp lf/library/examples/nat.risp
target/debug/risp test lf/library/tests/data.risp
```

### Mutual and nested recursion

In a `mutual` block, declare shared parameters once. Use each member's bare name in a field. For example, a tree can have a grove of children, and a grove can contain trees.

```lisp
(lf
  (mutual (params A)
    (inductive MTree (leaf A) (node Grove))
    (inductive Grove (empty) (cons MTree Grove))))
```

The [mutual example](examples/mutual.risp) proves that copying a tree preserves it. For a tree `t`, use `(induction t Q)` where `Q` states the corresponding claim for a grove. The current goal supplies the tree predicate. For a grove `xs`, use `(induction xs P)` with the tree predicate. Either way, the cases are `leaf`, `node`, `empty`, then `cons`. In the last case, `(intro head tail ih-head ih-tail)` gives the tree hypothesis first and the grove hypothesis second.

For nested recursion, use a previously declared container directly.

```lisp
(lf
  (inductive Seq (params A) (nil) (cons A Seq))
  (inductive Rose (params A) (node A (Seq Rose))))
```

The field has sort `Seq (Rose A)` and uses the existing `Seq-nil` and `Seq-cons` constructors. The [nested example](examples/nested.risp) proves that a fold preserves a pair of invariants. In `(induction t Q)`, `Q` is a predicate on the whole sequence of children. The cases are `node`, `nil`, then `cons`. The node gets the sequence hypothesis. The cons case gets hypotheses for the head tree and the remaining sequence.

The [expander](data/nested.risp) adds one member per distinct nested container sort in order of discovery, after the declared types. Repeated fields share that member. The first has operations such as `Rose-nested0-ind`, `Rose-nested0-fold` and `Rose-nested0-fold-cons`. For both forms of recursion, supply the uniform parameters to each fold, then one result sort per member, all branches in case order and the input value. Each branch receives the folded result of each recursive field in its original position.

### Indexed families

The [vector example](examples/vector.risp) uses `Nat` from [nat.risp](examples/nat.risp). Its elements have a length in their type.

```lisp
(lf
  (inductive Vec (params A) (indices (n Nat))
    (nil (result Nat-zero))
    (cons (k Nat) (x A) (xs (Vec k)) (result (app Nat-succ k)))))
```

Constructor fields are named. Each recursive field supplies only the indices, so `(Vec k)` retains parameter `A`. The final `result` supplies one expression per index. Use ordinary LF applications in index expressions. They can use earlier nonrecursive fields, parameters and earlier data symbols. Risp checks each expression at its declared sort.

In a proof, `v` has type `(El (app (app Vec A) n))`. After `(intro A n v)`, the step `(induction v)` abstracts both `n` and `v`. In the cons case, `(intro k x xs ih)` gives a hypothesis about `xs` at length `k`. The conclusion concerns the new vector at length `Nat-succ k`. The example uses this to prove that counting elements with `Vec-fold` returns the length index.

```sh
target/debug/risp test lf/library/tests/mutual.risp
target/debug/risp test lf/library/tests/nested.risp
target/debug/risp test lf/library/tests/indexed.risp
```

### Scope and assumptions

- These declarations describe data in the proof library. They do not create executable Risp types. The [parser](data/parse.risp) requires at least one field or constructor. The prefix `_d` is reserved for generated binders.
- Ordinary recursive references preserve all parameters. Nesting is allowed through fully applied earlier non-indexed datatypes and records. Function fields and parameter-changing recursion are unsupported.
- [Indexed declarations](data/indexed_parse.risp) allow multiple indices and direct recursive fields. They stand alone, outside mutual groups, and cannot serve as ordinary field sorts. Folds return a fixed sort. The tactic requires distinct index variables introduced by `intro` and keeps other hypotheses fixed. For a concrete index, supply the predicate and cases explicitly to the generated induction principle.

### Datatype foundation

For standalone nonrecursive inductives and structures, the [generator](data/finite.risp) defines each type, constructor, induction principle, fold and fold equation as an LF `theorem` over the [fixed datatype rules](data/foundation.risp). The [constructor proofs](data/confusion.risp) establish disjointness in both directions and injectivity of every field. For example, `Flag-off-ne-Flag-on` proves that the flags differ, and `Decision-ok-inj-0` extracts equality of the first fields from an equality of successful results. Field numbering starts at zero.

Each constructor's fields form a product ending in unit. A sum selects a constructor. Tags distinguish declarations of identical shape and include all parameters, even unused ones. To interpret the fixed rules, take unit to have one inhabitant, a product to consist of ordered pairs, and a sum to consist of values marked left or right. The induction rules examine these alternatives. The fold rules select the corresponding branch. The step rules compose this computation with an equality supplied by the caller. Injectivity follows from equality of the components, and opposite sum tags cannot be equal. These interpretations explain the assumptions. LF type-checks the fixed rules and checks each generated proof relative to them.

For recursive, mutual, nested and indexed declarations, the [group generator](data/group.risp) and [indexed generator](data/indexed.risp) still introduce datatype-specific LF rules. Use ordinary checking for these examples. In both modes, [case analysis](data/cases.risp) follows from induction by ignoring the induction hypotheses. The [record generator](data/record.risp) derives projections, projection equations and reconstruction. Fold and projection equations are propositional equalities, available to `rw` and `simp`.

## PathWard readiness

The [worked proof](examples/ready.risp) models PathWard's `RuntimeProofs.ready_contract`. For every combination of draining `d`, serving `s`, TLS `t` and certificate validity `c`, it proves

```text
ready d s t c = ok true  ↔  d = false ∧ s = true ∧ (t = false ∨ c = true)
```

The left side runs a sequence of conditional choices in LF. The right side is a logical specification. The proof first removes the `ok` constructor with `ok-iff`. Its forward direction uses injectivity, and its reverse direction uses `rw` and `rfl`. The main proof uses `cases` and `simp` in evaluation order, so a draining system needs no further split. Simplifying before the next split keeps the proof within the native LF conversion budget.

```sh
target/debug/risp lf/library/examples/ready.risp
target/debug/risp test lf/library/tests/phase1.risp
```

The [client proof](tests/staged_examples.risp) imports `ready_contract` and uses its reverse implication. When the endpoint is serving, is not draining and has TLS disabled, it is ready regardless of the certificate flag.

The theorem concerns the Risp LF model. Checking it requires no Rust source, external extraction or Lean.

## Standard proof library

Import `check-standard` from [proof.risp](proof.risp) to load Booleans, quantifiers and finite lists. For strict checking, pass `#t` for `standard` in `proof-source` or `proof-audit`. The smaller signature leaves those names available for your own definitions.

Each standard module exports `declarations`. For instance, [the option module](std/option.risp) gives the datatype as quoted Risp data, uses `define` for `Option-map` and uses `theorem` for its identity proof. The [CMTT constructors](staged/constructors.risp) build the binders and proof terms from these arguments. The checker verifies the resulting declarations in order.

You can also extend a module before staging. The [module tests](tests/staged_modules.risp) import `declarations` from `std/option.risp` under the name `option`, append a proof with `list-push`, and stage the result with `stage-inductives`. The proof takes excluded middle as a local hypothesis. Run it with `target/debug/risp test lf/library/tests/staged_modules.risp`.

| Loaded by `check-standard` | Definitions and checked lemmas |
| --- | --- |
| [Booleans](std/bool.risp) | `IsTrue b` means `b = Bool-true`. The lemmas `and-true-iff`, `or-true-iff` and `not-true-iff` connect `bAnd`, `bOr` and `bNot` to logical operations. |
| [Quantifiers and equivalences](std/quantifiers.risp) | `exists-map`, `not-exists-iff`, `iff-and`, `iff-not`, `not-or-iff` and `iff-interleave`. Use `Forall` and `Exists` inside propositions and LF `Pi` for parameters of a theorem. |
| [Membership](std/membership.risp) | `List-mem A y xs` uses element equality. `List-all A P xs` means ∀ y, y ∈ xs → P y. Introduction, elimination and the empty and nonempty list laws are proved. |
| [Lists](std/list.risp) | `List-cases`, `List-pairwise`, `List-any` and their computation laws. `List-not-any-iff-all` proves that a failed search is equivalent to every member failing the predicate. |

For additional modules, pass the names under [std](std) without paths or extensions. The loader accepts known module names and preserves the order you supply. Include dependencies first. To see which rules the proof of commutativity uses, run the following from the repository root.

```sh
target/debug/risp - <<'RISP'
(import "lf/library/standard.risp" standard-modules)
(import "lf/library/proof.risp" proof-audit)

(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok files (standard-modules (list String "nat" "option")))
    (let-ok report (proof-audit files #t #f))
    (let-ok deps (from-checked (json-get report "Nat-add-comm") "missing Nat-add-comm"))
    (ok (print (json-stringify deps)))))
RISP
```

To check your own [Risp proofs](#write-proofs-in-risp), append the named block returned by `stage-theorems` with `(list-push files file)` before calling `proof-audit`.

- [Search](std/search.risp) proves `List-any-iff-exists`. A successful search gives a witness satisfying both membership and the predicate. Both search theorems ask for a pointwise proof that the Boolean test agrees with the predicate.
- [Option](std/option.risp) derives `none` and `some` through the finite datatype generator. It proves the equations for `Option-map` and `Option-getD`, plus identity and composition for mapping. It can also load without the standard signature.
- [Natural numbers](std/nat.risp) represents `Nat` by lists of a singleton type. The file derives induction, cases, fold, list length and addition, including associativity and commutativity.
- [Order](std/order.risp) uses truncated subtraction to define `m ≤ n` as `m - n = 0` and `m < n` as `succ m ≤ n`. The reflection lemmas `Nat-leb-iff` and `Nat-ltb-iff` connect Boolean comparisons to those propositions. Decidability follows by cases on the Boolean result.
- [Universe arithmetic](std/universe.risp) proves equations for `Level-max`, `Level-imax` and the universe of a dependent function. Load `nat` and `order` first. See [staged rewriting](#proof-producing-staged-rewriting).
- [Bounds](std/bounds.risp) proves `withinBounds n = true ↔ 0 < n ∧ n ≤ 4096` using the order lemmas. The numeral is one doubled twelve times. The [boundary tests](tests/fixtures/bounds.risp) check the numeral, rejection of 0 and 4097, and acceptance of 1 and 4096.
- [Results](std/result.risp) derives `Result A` with constructors `ok`, `fail` and `div` from the finite datatype foundation. It defines `Bool-ite` and `Option-guard`, and proves `Option-guard A b x = some y ↔ b = true ∧ y = x`.
- [Guarded results](std/guarded-result.risp) proves that `ok (if b then v else none) = ok (some y)` is equivalent to `b = true ∧ v = some y`. Load option and result first.
- [Lookup](std/lookup.risp) defines `List-lookup A B matches select xs` by list recursion. It returns `select x` for the first matching element, even if that result is `none`. Load search, option and result first. The theorem `List-lookup-sound` recovers a matching member whose selection produced the returned value.
- [Lookup completeness](std/lookup-complete.risp) proves `List-lookup-complete`. For a member `x` of a list with pairwise distinct keys, looking up its key returns `select x`. This requires a Boolean comparison that reflects key equality. Load lookup first.

Use `(El Bool)`, `(El (app List A))` and `(El Nat)` in LF signatures. The datatype parser only registers sorts introduced by datatype declarations. For a record containing a standard sort, declare a field of type parameter `A` and specialize the record to the desired sort in LF. The [vector example](examples/vector.risp) uses the registered [example Nat](examples/nat.risp) for an index. Load only one definition of `Nat` in a signature.

The standard library extends the trusted foundation with three fixed signatures. [bool-base.risp](std/bool-base.risp) specifies two distinct Boolean constructors, induction and folding. [quantifier-base.risp](std/quantifier-base.risp) gives constructive introduction and elimination for both quantifiers. [list-base.risp](std/list-base.risp) specifies list constructors, induction and structural recursion into elements and propositions. A recursion step receives the head, original tail and recursive result. Its equations use equality for elements and logical equivalence for propositions. The native checker checks the types of these rules. Their intended semantics remain assumptions. The standard checker supplies these signatures automatically and rejects handwritten rules in additional inputs, even if they carry a signature module's filename.

## PathWard rule validation

[valid-rules.risp](examples/valid-rules.risp) models `contains`, `validRules` and `valid_rules_contract` from PathWard's `proofs/RulesProofs.lean`. For any finite list of publications the theorem states

```text
validRules rs = true ↔
  (∀ r ∈ rs, canonical (path r) = true ∧ targetCanonical (target r) = true) ∧
  Pairwise (λ r s, path r ≠ path s) rs
```

`Publication` and `Bytes` are arbitrary sorts. The projections return the underlying path and target values. Both canonicality tests are arbitrary Boolean functions. The parameter `correct` requires `equal p q = true ↔ p = q` for every pair of byte values. The proof therefore applies to PathWard's functions given that law. It does not implement byte comparison, certify either canonicality algorithm or connect the model to Rust.

The proof uses induction on the list. The empty list passes and both conditions hold vacuously. For a head and tail, `List-not-any-iff-all` converts the failed path search into inequality with every later path. The induction hypothesis supplies both conditions for the tail. `iff-interleave` regroups the conjunctions to match `List-all-cons` and `List-pairwise-cons`. The derived lemma `via` lets both directions share the search result using implication introduction and elimination. This keeps the proof within the native checker's conversion budget.

```sh
target/debug/risp lf/library/examples/valid-rules.risp
target/debug/risp test lf/library/tests/phase2.risp
```

## PathWard compiler contract

[compile.risp](examples/compile.risp) proves the model of PathWard's `RulesProofs.compile_contract` for every input slice `rs` and proposed output `out`. Write `xs` for the list obtained by projecting `rs`.

```text
compile rs = ok (some out) ↔
  out = rs ∧
  (0 < length xs ∧ length xs ≤ 4096) ∧
  (∀ r ∈ xs, canonical (path r) = true ∧ targetCanonical (target r) = true) ∧
  Pairwise (λ r s, path r ≠ path s) xs
```

The LF definition uses PathWard's pure `compile_eq` behavior. It returns `ok (some rs)` when the bounds and `validRules` checks pass, and `ok none` otherwise. The proof of `compile_iff` uses the injectivity of `ok` and the guard lemma. The final theorem applies `withinBounds-iff` and the [previous proof of valid_rules_contract](examples/valid-rules.risp). The `tauto` tactic proves the logical step that puts preservation first. Equality concerns the whole slice, even if two slices can project to the same list.

The model uses the same abstract projections, canonicality tests and path equality premise as the rule-validation theorem. The correspondence between the pure function and PathWard's Rust implementation lies outside this proof. Checking requires only Risp.

```sh
target/debug/risp lf/library/examples/compile.risp
target/debug/risp test lf/library/tests/phase3.risp
```

### Modular checking and replay

The native LF checker normalizes transparent theorem bodies. Checking the entire compiler or lookup example in one invocation exceeds its conversion budget. [Modular checking](modules.risp) verifies each proof ending in `Holds` separately with the existing binary. If a proof uses an earlier proof `h : P`, Risp binds `h` as a parameter of exactly type `P` in the new obligation. It obtains that type only after checking the earlier body. Substituting the verified proof for the parameter justifies the result. No extra LF rules are generated.

If one obligation still exceeds the native conversion budget, the modular checker tries two smaller checks. This happens when proving [compiled lookup](#pathward-compiled-lookup), where the proof can use the established contract of `lookup` without unfolding its implementation repeatedly.

1. Check the same proof with the referenced definitions as parameters of their declared types, in declaration order. The proof must work for arbitrary values of those parameters.
2. Apply this checked generalization to the original definitions and check that it proves exactly the original obligation.

Both checks retain the original definition prefix and must pass. If a proof needs to unfold one of these definitions, generalization can fail. In that case a smaller lemma may be needed. Ordinary type errors never trigger the retry.

The [Risp module](modules.risp) tracks dependencies and invokes the native checker for each obligation. Types and computational definitions cannot depend on earlier proof bodies. Forward references and duplicate names are rejected. `check-modular` includes the standard signature and enforces strict checking. Use `proof-audit` with `#t #t` to inspect transitive rule dependencies for the original statements.

For replay, pass the `(List Json)` from `proof-source` directly to `replay-proofs` with the same standard signature setting. Replay compares the complete foundation prefix block by block, including proof bodies. It derives each obligation again without running tactics. For an existing LF certificate, use `read-sources` followed by `joined-sources` from [sources.risp](sources.risp) to parse the blocks and remove their diagnostic labels.

The [compiler](examples/compile.risp), [lookup](examples/lookup.risp), [lookup completeness](examples/lookup-complete.risp) and [compiled lookup](examples/compiled-lookup.risp) modules export `sources` as well as `proof`. Use `sources` to include the module's dependencies in order. This client appends the [boundary tests](tests/fixtures/bounds.risp) to the compiler proof and replays the combined result.

```sh
target/debug/risp - <<'RISP'
(import "lf/library/examples/compile.risp" sources)
(import "lf/library/tests/fixtures/bounds.risp" (proof as bounds-fixture))
(import "lf/library/proof.risp" proof-source replay-proofs)
(def main () ((args (List String))) (Result Unit)
  (begin
    (let-ok files (sources))
    (let-ok bounds (bounds-fixture))
    (let-ok blocks (proof-source (list-push files bounds) #t #t))
    (replay-proofs blocks #t)))
RISP
```

## PathWard lookup soundness

[lookup.risp](examples/lookup.risp) models `lookupSpec` and proves `lookup_spec_sound` from PathWard's `proofs/RulesProofs.lean`. For any query `p`, list of publications `rs` and target slice `target`, the theorem states

```text
lookupSpec p rs = some target →
  ∃ r ∈ rs, p = r.path.val ∧ r.target = target ∧ targetCanonical target.val = true
```

The [list proof](std/lookup.risp) uses induction. An empty list cannot return `some`. In the nonempty case, `by-cases` splits on the path test and `rw-at` simplifies the success hypothesis. A match provides the head as witness. A miss lets the proof use the induction hypothesis and lift the witness from the tail.

The PathWard proof opens this witness with `obtain`. The equality test must return true exactly when the byte sequences are equal. The projections and canonicality test are parameters. The proof uses `Option-guard-iff` to get equality of **whole target slices** and transfers canonicality to the returned slice. It requires no validity, uniqueness, length or query canonicality assumption. It proves soundness of the LF function independently of the compiler contract.

```sh
target/debug/risp lf/library/examples/lookup.risp
target/debug/risp test lf/library/tests/phase4.risp
```

Use [modular replay](#modular-checking-and-replay) to check the expanded proof without running tactics. The [branch tests](tests/fixtures/lookup.risp) check that a mismatch continues the search and an invalid first match stops it, even if a later match would yield a valid target. The [contract test](tests/phase4.risp) also checks that reversing the canonicality claim makes the proof fail.

## PathWard lookup completeness

[lookup-complete.risp](examples/lookup-complete.risp) proves the LF version of `lookup_spec_complete` from PathWard's `proofs/RulesProofs.lean`. Every publication in a valid table can be found by its path, with its whole target slice preserved.

```text
validRules rs = true → r ∈ rs → lookupSpec r.path.val rs = some r.target
```

The proof uses the same abstract projections, Boolean tests and path equality law as the earlier examples. It passes `val (targetOf r)` to the validator and returns `targetOf r` from lookup. No injectivity of `val`, table size bound or compilation hypothesis is required.

1. `(mp valid valid_rules_contract _ _ _ _ _ _ _ correct)` uses the [validation theorem](examples/valid-rules.risp) to recover canonicality for every member and pairwise distinct paths. The explicit `correct` argument supplies the comparison law.
2. `(specialize checks r member)` obtains the checks for this publication. Its target passed validation.
3. [List-lookup-complete](std/lookup-complete.risp) proves by induction that a lookup at a member's key selects that member. In the tail case, pairwise distinctness excludes a match at the head. The proof then applies the induction hypothesis to the tail's distinctness and membership proofs.
4. `Option-guard-iff` turns the successful target check into a result of `some r.target`.

```sh
target/debug/risp lf/library/examples/lookup-complete.risp
target/debug/risp test lf/library/tests/phase5.risp
```

The [concrete examples](tests/fixtures/lookup-complete.risp) use two publications with different target slices that project to the same bytes. For distinct paths, direct computation and an application of `lookup_spec_complete` both find the second slice. Giving both publications the same path fails validation and makes lookup return the first slice. The [negative test](tests/phase5.risp) changes the validator's target projection to the path and checks that the proof fails.

## PathWard compiled lookup

[compiled-lookup.risp](examples/compiled-lookup.risp) proves the LF model of PathWard's `RulesProofs.compiled_lookup_iff`. For every query slice `p`, candidate target slice `target`, input table `rs` and output table `out`, successful compilation gives the following contract.

```text
compile rs = ok (some out) →
  (lookup p out = ok (some target) ↔
    ∃ r ∈ rs.val, p.val = r.path.val ∧ r.target = target)
```

The LF definition of `lookup` follows the pure equation `lookup_eq` in PathWard's `proofs/RulesProofs.lean`. It checks that the table contains at most 4096 rows and that the query bytes are canonical. When both checks pass it returns `ok (lookupSpec p.val out.val)`. Otherwise it returns `ok none`. Only compilation requires a nonempty table.

- `lookup-hit-iff` characterizes success on any table, including the two guards and a successful `lookupSpec` result.
- `lookup_spec_iff` combines soundness and completeness for a valid list. A matching publication supplies canonicality of the query via path equality. The result preserves the whole target slice.
- `compiled_lookup_iff` uses `compile_contract` to replace the output with the input and obtain the length bound and validation facts. It recovers the Boolean validation result with `valid_rules_contract` and combines the preceding equivalences.

The model uses separate sorts for publication tables and byte slices. The projections, canonicality tests and equality test are parameters. Equality of byte sequences must agree with the Boolean comparison. The theorem needs no additional assumptions about the query or declarations. The proof concerns these LF functions and makes no claim about Rust extraction.

```sh
target/debug/risp lf/library/examples/compiled-lookup.risp
target/debug/risp test lf/library/tests/phase6.risp
```

The [singleton example](tests/fixtures/compiled-lookup.risp) compiles a table mapping `false` to `true`. It uses both directions to establish the configured hit and exclude a different returned target. The [negative test](tests/phase6.risp) changes the inclusive size check to a strict comparison in memory and expects verification to fail. Use [modular replay](#modular-checking-and-replay) to check the expanded proof without tactics.

## Universe hierarchy and polymorphism

[The Phase 7 client](tests/phase7.risp) imports the proofs in [universes.risp](examples/universes.risp) and [universe-logic.risp](examples/universe-logic.risp) in dependency order. Each module uses `stage-universes` in its `proof` function.

```sh
target/debug/risp lf/library/examples/universe-logic.risp
target/debug/risp test lf/library/tests/levels.risp
target/debug/risp test lf/library/tests/universe_normal.risp
target/debug/risp test lf/library/tests/universe_sorts.risp
target/debug/risp test lf/library/tests/universes.risp
target/debug/risp test lf/library/tests/phase7.risp
```

Use `invoke universe` with the name, level parameters, full statement and proof. Keep the `Pi` binders and the `by` block in the quoted data.

```scheme
(invoke universe (symbol id)
  (quote (u))
  (quote (Pi (A (Sort u)) (Pi (x A) A)))
  (quote (by (intro A x) (exact x))))
```

Staging produces the first declaration below. It works for both proofs and data. The second declaration specializes it to propositions. The third uses it for types at an arbitrary level.

```lisp
(universes
  (theorem id (levels u)
    (Pi (A (Sort u)) (Pi (x A) A))
    (by (intro A x) (exact x)))

  (theorem proof-id (levels)
    (Pi (p Prop) (Pi (h p) p))
    (inst id 0))

  (theorem data-id (levels v)
    (Pi (A (Type v)) (Pi (x A) A))
    (by (intro A x) (apply (inst id (succ v))) (exact x))))
```

The staged form is `(theorem name (levels ...) type term)`. Supply `(quote ())` to generate `(levels)` for a monomorphic declaration. Parameters are independent and local to the declaration. Risp checks the statement and body with symbolic levels before making the declaration available. Use `(inst name u v)` to supply all level arguments in order. Bare references work for monomorphic declarations. Level expressions allow nonnegative decimal numerals, parameters, `(succ u)`, `(max u v ...)` and `(imax u v)`.

| Expression | Meaning |
| --- | --- |
| `(Sort u)` | A universe whose type is `(Sort (succ u))`. |
| `Prop` | `(Sort 0)`. A proposition is itself a type of proofs. |
| `(Type u)` | `(Sort (succ u))`. For example, `(Type 0)` inhabits `(Type 1)`. |
| `(Pi (x A) B)` | If `A` has sort `u` and `B` has sort `v` under `x`, the product has sort `(imax u v)`. This is zero when `v` is zero and `max u v` otherwise. |

Write functions as `(lam x body)`, apply them with `(app f x)` or `(apps f x y)`, and supply a type with `(the type term)` when a lambda needs one. Use fresh binder names. The existing `intro`, `apply` and `exact` tactics generate terms that the [checker](universe/kernel.risp) checks again. [universes.risp](examples/universes.risp) defines a dependent function space whose fibers can be propositions. [universe-logic.risp](examples/universe-logic.risp) defines Leibniz equality and proves that a function with a left inverse is injective for a domain in `Type u` and codomain in `Type v`.

The [level checker](universe/levels.risp) normalizes maxima of variables and offsets, splitting unresolved `imax` conditions into zero and successor cases as needed. [Term conversion](universe/normal.risp) accounts for renaming, beta reduction and unfolding earlier definitions. It uses exact universe equality. There are no implicit lifts, inferred level arguments or proof irrelevance. Numerals and offsets use checked `U32` arithmetic. Normalization is eager and comparing many independent `imax` conditions can take exponential time.

**Trust and replay.** Import `check-universes`, `universe-audit`, `universe-source` and `replay-universes` from [universe/library.risp](universe/library.risp). The first three take an ordered list of `(Pair String Json)` modules, each with a `universes` block. All check the declarations and reject user axioms and rules. `universe-audit` reports theorems and datatype primitives, preserving the syntax trees for types, universes and source declarations. `universe-source` returns one checked `Json` block with tactics expanded. Pass that block directly to `replay-universes` to verify the proof terms independently of tactic search.

This path trusts the dependent type checker written in Risp. It runs without Lean and has no separate native LF verification. The ordinary `(lf ...)` signature, standard lemmas and modular checking remain specific to native LF.

## Universe-polymorphic datatypes

Inside `(universes ...)`, declare the levels, uniform parameters and result universe explicitly. This record combines types from two universes. The function takes the first element of a nonempty sequence packaged with its tail.

```lisp
(universes
  (structure Pair (levels u v) (params (A (Type u)) (B (Type v)))
    (Type (max u v))
    (fst A) (snd B))

  (inductive Seq (levels u) (params (A (Type u))) (Type u)
    (nil)
    (cons (x A) (xs Seq)))

  (theorem first (levels u)
    (Pi (A (Type u))
      (Pi (p (apps (inst Pair u u) A (app (inst Seq u) A))) A))
    (by (intro A p)
        (exact (apps (inst Pair-fst u u) A (app (inst Seq u) A) p)))))
```

Use `(levels)` and `(params)` for empty lists. Each stored field must fit in the declared universe for **every** assignment of levels. For example, a field of type `A` with `A : Type u` fits in `Type u`. A field declared `(carrier (Type u))` needs `Type (succ u)`. Parameters and earlier fields can occur in later field types. In [the dependent record example](examples/universe-records.risp), the type of `Pack-point p` is `Pack-carrier p`. Projection of a freshly built record reduces to the original field.

| Operation | Arguments after explicit level instantiation |
| --- | --- |
| `Pair-mk`, `Pair-fst`, `Pair-snd` | Supply `A B`, then both fields to construct a pair or one pair to project a field. |
| `Seq-nil`, `Seq-cons` | Supply `A`, then the constructor fields in order. Bare `Seq` in a field retains all parameters. |
| `(inst Seq-rec u w)` | Supply `A`, a motive mapping sequences to `Sort w`, the two branches and the sequence. The cons branch receives the head, tail and recursive result for that tail. |
| `(inst Seq-ind u)` | The recursor specialized to a proposition-valued motive. The tactic `(induction xs)` infers the motive from the goal and opens one case per constructor. |
| `(inst Seq-fold u w)` | Supply `A`, a fixed result type in `Sort w`, the two branches and the sequence. Each recursive field is replaced by its folded result. Use `(succ v)` for a result in `Type v`. |

[The sequence example](examples/universe-inductive.risp) maps between different universes and proves that mapping the identity leaves the sequence unchanged. [The vector example](examples/universe-vector.risp) adds `(indices (n Nat))` after the result universe. Constructor results specify indices with `(result ...)`. A recursive field `(xs (Vec k))` retains the element type and uses length `k`. Supply the indices immediately before the value in a recursor, induction principle or fold. The induction tactic generalizes distinct index variables introduced by `intro`. The example proves that counting constructors gives the length index.

```sh
target/debug/risp lf/library/examples/universe-vector.risp
target/debug/risp test lf/library/tests/phase8.risp
target/debug/risp test lf/library/tests/universe_data.risp
target/debug/risp test lf/library/tests/universe_induction.risp
target/debug/risp test lf/library/tests/universe_vector.risp
```

**Scope.** The [validator](universe/validate.risp) accepts nonrecursive structures and inductives with direct, uniform recursion. A recursive child's indices must be earlier parameters or nonrecursive field variables. Later field types and result indices cannot depend on recursive fields. The result universe must be strictly above `Prop`, though fields can store proofs. Each declaration needs at least one field or constructor. The prefix `_d` is reserved for generated binders. Mutual and nested recursion are available in the [ordinary LF mode](#mutual-and-nested-recursion) only.

**Trust.** The [datatype checker](universe/data.risp) introduces distinct families, constructors, projections and dependent recursors. Their computation rules are part of [term conversion](universe/normal.risp). The [generator](universe/derived.risp) builds `-ind` and `-fold` as ordinary checked theorems. The audit lists these separately under `primitives` and `derived` for each datatype. An empty `rules` list means there were no user assumptions. Replay validates the original datatype declarations and regenerates their operations.

## Proof-producing staged rewriting

Put `(stage-rw levels data)` in the quoted tactic steps of a native proof. It rewrites the current `Holds` goal, then passes the new goal to the next tactic. Finish with `(rfl)`, `(exact h)` or another proof. The emitted theorem retains the original statement. Native LF checks every step connecting it to the simplified goal.

The [universe example](examples/staged-rewrite.risp) reduces the universe of a dependent function into `Prop`. Given any family of carriers `U` indexed by level, it transports a property of `U 0` back to the original carrier.

```scheme
(invoke theorem (symbol staged-pi-prop)
  (quote
    ((u (El Nat))
     (U (Pi (n (El Nat)) Sort))
     (P (Pi (A Sort) Prop))
     (h (Holds (app P (app U Nat-zero))))))
  (quote (Holds (app P (app U (apps Level-Pi (app Level-Type u) Level-Prop)))))
  (quote
    ((intro u U P h)
     (stage-rw levels)
     (exact h))))
```

| Selector | Equations |
| --- | --- |
| `levels` | [Universe arithmetic](std/universe.risp) over `(El Nat)`. `Level-Prop` is zero, `Level-Type u` is its argument's successor, and `Level-Pi` computes `Level-imax`. The maximum rules reduce zeros, equal arguments and pairs of successors. `imax u 0` reduces to zero and `imax u (succ v)` to `max u (succ v)`. |
| `data` | Available `Eq` equations named for a fold, recursor or projection with a matching operation on the left. This includes `Nat-fold-succ`, `List-rec-cons` and generated record projection equations. See the [constructor and projection example](examples/staged-data.risp). |
| A lemma or hypothesis name | A forward equality with a fixed left-hand head and all parameters inferable from that side. Use ordinary `rw` for reverse orientation or explicit arguments. |

Selectors combine in order. After a successful match the rewriter restarts, so projecting a field can expose a constructor for a fold. It rejects a tactic that makes no progress, repeated goals and runs longer than 48 rewrites. Symbolic expressions without a matching computation equation remain in the goal.

The [generator](staged/generate.risp) builds a CMTT box for each distinct selected equation. Each box uses `clo` to pass the goal to its predecessor. The [rewrite runtime](staged/runtime.risp) uses the existing [equality matcher](tactic/rewrite.risp) and keeps the first successful match in selection order. Applications of `eq-subst-rev` transport the final proof back through each step.

`stage-source` returns ordinary Risp source exporting `rewrite`. It imports `stage-run` and `stage-attempt` from `lf/library/staged/runtime.risp`, so run it from the checkout root. The goal is a separate runtime argument. The [engine test](tests/staged_engine.risp) executes a single generated plan on two different goals.

[The Phase 9 client](tests/phase9.risp) checks these two examples separately to stay within the native checker's per-file conversion budget. It passes the output of `proof-source` back to native LF without the tactic engine and checks that altering the evidence fails.

```sh
target/debug/risp lf/library/examples/staged-rewrite.risp
target/debug/risp test lf/library/tests/staged_engine.risp
target/debug/risp test lf/library/tests/phase9.risp
```

**Scope and trust.** These proofs use the existing LF foundations for equality and datatypes. The universe arithmetic adds only definitions and proved equations. The staged program has no authority to add a conversion rule or admit a theorem. This tactic proves propositional rewrites of level expressions and datatype operations in native LF. Native definitional equality is unchanged. The separate `(universes ...)` language and its datatype declarations still use the Risp checker described above.

## Contextual staging

Executable CMTT lives in the [standard library](../../stdlib/cmtt/README.md). Import [stdlib/cmtt.risp](../../stdlib/cmtt.risp) directly for code generation. The proof adapter adds dependent types, replay and erasure.

Use [contextual.risp](contextual.risp) to compose code that still needs variables from its caller. A box of type `[Ψ]A` contains a term of type `A` whose ordinary variables must come from the typed context `Ψ`. For example, `offset` below needs two words. Its caller supplies one from its own context and computes the other locally.

```scheme
(import "../contextual.risp" read-contextual contextual-residual)

(def declarations () () Datum
  (quote
    (contextual
      (letbox offset (box ((x U32) (step U32)) U32 (add x step)))
      (emit advance
        (box ((start U32)) U32
          (let (delta U32) (add 1 1)
            (clo offset ((step delta) (x start)))))))))
```

The syntax follows the distinction between ordinary variables and modal variables in [Nanevski, Pfenning and Pientka’s Contextual Modal Type Theory, §4.1](https://www.cs.cmu.edu/~fp/papers/tocl07.pdf#page=14). Each `letbox` binds a code fragment for the rest of this module. Each `box` starts a fresh ordinary context. A box can use earlier fragments only through `clo`. One final `emit` names the public function.

- `(clo offset ((step delta) (x start)))` supplies a simultaneous substitution. Both right sides are scoped in the caller. Their labels must cover the formal context exactly once, including unused parameters. A closed fragment takes `()`.
- Risp orders the arguments by the declaration of `offset` and passes them by value. The [phase checker](../../stdlib/cmtt/phase-check.risp) checks the resulting `glet`, `code` and `splice`. Reusing a box is legal. Passing the same owned `Datum` twice can cause a move error even when the callee ignores it.
- In this single-phase syntax, executable types are `U32`, `Bool` and `Datum`. Terms include variables, words, booleans, `add`, `is-zero`, `if`, `cons`, `(empty)` for the empty datum, `(let (x T) value body)` and `clo`. A local binder must be fresh in its scope. The initializer is outside that scope.

The [runnable example](examples/contextual.risp) folds the addition of two literals and composes the open fragment twice. The call with 38 prints `(word 42)`. From the checkout root, set `RISP` to an existing interpreter if it is outside this checkout.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" lf/library/examples/contextual.risp
"$RISP" test lf/library/tests/contextual.risp
```

| Function | Result |
| --- | --- |
| `read-contextual file producer` | Runs a trusted zero-argument Risp function and decodes its `Datum` as an unchecked syntax tree. |
| `stage-contextual program` | Checks all templates and returns a `staged N` tree without executing generators, or a replayable `universes` block for dependent proofs. |
| `map-contextual program visit` | Checks the input, visits terms bottom up with their ordinary context, and rechecks the transformed module with the original box interfaces. |
| `contextual-residual program` | Evaluates generators in Risp or extracts a checked dependent computation. Returns ordinary Risp source. |
| `contextual-direct program` | Lowers simple boxes directly. Uses the phase evaluator for explicit phases and the proof extractor for dependent boxes. |
| `contextual-bounded program budget` | Checks and evaluates an executable module with one shared generator budget. |
| `map-contextual-direct program visit` | Like `map-contextual`, using direct checks for executable boxes and replay for dependent boxes. |

A visitor takes the context and a term as two `Json` trees and returns `(Result Json)`. It sees the extended context under a binder, including in nested substitutions. The [traversal](../../stdlib/cmtt/context.risp) is inspired by computation over open syntax in [Hu and Pientka’s DeLaM](https://hustmphrrr.github.io/asset/papers/popl25.pdf). Producers and visitors run as ordinary trusted Risp programs. Rechecking enforces the declared interfaces and scope, plus ownership for executable code. A visitor can still change what the code computes.

### Dependent contextual types

Start a module with `(contextual (dependent u v) ...)` to bind symbolic universe levels for every box. Use `(dependent)` for a module with no level parameters. Each binder may depend on earlier entries in the context. The result type can mention all of them. For example, `keep` expects a proof of `P x`. Its caller must supply evidence at the chosen index.

```scheme
(quote
  (contextual (dependent u)
    (letbox keep
      (box ((A (Type u)) (P (Pi (t A) Prop)) (x A) (p (app P x)))
        (app P x) p))
    (emit use-keep
      (box ((T (Type u)) (Q (Pi (s T) Prop)) (y T) (h (app Q y)))
        (app Q y)
        (clo keep ((p h) (P Q) (x y) (A T)))))))
```

The [dependent elaborator](staged/dependent.risp) wraps the context in `Pi` binders and the body in lambdas. It orders the named arguments by the formal context, so the checker first substitutes `T`, `Q` and `y` and then checks `h` against `Q y`. Even if `z` also has type `T`, a proof of `Q z` will fail unless the two types are definitionally equal. The [dependent tests](tests/dependent_context.risp) also use closures in parameter types and the result type.

Dependent terms support variables, `Prop`, `Type`, `Sort`, `Pi`, `lam`, `app`, `apps`, `the` and `clo`. The result of `stage-contextual` is a structured `universes` block. Pass it to [replay-universes](universe/library.risp) or import it as a named module with `universe-source`. The final `emit` name is available to later proof modules. The Risp universe checker verifies the block, including unused declarations. Use [runtime proof erasure](#runtime-proof-erasure) to extract supported computations. The universe checker is written in Risp and is separate from native LF verification.

### Context polymorphism

Use `ctx-lam` to write a box once for an unknown prefix `G`. Supply a concrete prefix and earlier boxes using `ctx-app`. Both executable and dependent modules use these forms.

```scheme
(quote
  (contextual
    (letbox bump (ctx-lam G ((value U32))
      (box (G (delta U32)) U32 (add (clo value (wk G)) delta))))
    (letbox number (box ((n U32)) U32 n))
    (letbox shifted (ctx-app bump ((n U32)) ((value number))))
    (emit answer (box () U32 (clo shifted ((n 40) (delta 2)))))))
```

Here `value` has contextual type `[G]U32`. Weakening with `(wk G)` makes it available under the extra binder `delta`. The code in `bump` cannot name `n`, even if every call happens to supply it. The instantiated `shifted` box has context `((n U32) (delta U32))`.

- The [expander](../../stdlib/cmtt/polymorphic.risp) checks the abstraction with private parameters independent of any concrete prefix. It checks each application again with the supplied boxes. The prefix can be empty. The suffix must use fresh names.
- Supply every formal by name exactly once. Each actual box must declare the same prefix, including binder names, order and type syntax. Use an ordinary box with `clo` for explicit renaming. A call evaluates each supplied box once, in formal order. Passing one owned `Datum` to two arguments can therefore fail the move check.
- In dependent mode a formal's type may use earlier parameters through `(clo name (wk G))`. The suffix and result type can refer to them too. The [combined example](examples/dependent-context.risp) takes a type and a point over `G`, then applies a dependent function at that point. Its two instances return terms of type `B x` and `B (f x)`.
- The single-name form is shorthand for one context. Applications specialize a prior abstraction at concrete contexts. Contexts are compile-time syntax. They are never runtime values. The [name allocator](../../stdlib/cmtt/names.risp) chooses fresh binders and declarations. Source identifiers beginning with `__cm-` are legal.

`map-contextual` visits the abstraction body once. Its context starts with the abstract prefix names in declaration order. A lambda whose domain comes from the expected type adds `(name inferred)` to the visitor context. Visitors receive source syntax and the library rechecks all instances after the visit.

Run the [example](examples/dependent-context.risp) and the [polymorphism tests](tests/context_poly.risp) from the checkout root with the existing interpreter.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" lf/library/examples/dependent-context.risp
"$RISP" test lf/library/tests/dependent_context.risp
"$RISP" test lf/library/tests/context_poly.risp
```

### Multiple abstract contexts

A list of context names in `ctx-lam` introduces independent prefixes. Give each formal its prefix and type. Here the left box sees only `x` and the right box sees only `y`.

```scheme
(quote
  (contextual
    (letbox sum
      (ctx-lam (G H) ((left G U32) (right H U32))
        (box (G H) U32 (add (clo left (wk G)) (clo right (wk H))))))
    (letbox first-value (box ((x U32)) U32 x))
    (letbox second-value (box ((y U32)) U32 y))
    (emit combine
      (ctx-app sum ((H ((y U32))) (G ((x U32))))
        ((right second-value) (left first-value))))))
```

The instance takes `x` then `y` because the declaration says `(G H)`. The order of the named assignments in `ctx-app` does not affect that order. Use every prefix exactly once. Each group may be empty. The ordinary binder names across groups and the local suffix must be distinct. An argument must match its own group exactly, and `(wk H)` cannot stand in for `(wk G)`. The [tests](tests/multiple_contexts.risp) cover three prefixes, independent owned arguments, dependent types and scope errors.

### Runtime proof erasure

The [erasure example](examples/erased-context.risp) supplies a type and a value from one context and a proposition and proof from another. The callback takes a proof before its data argument. The [extractor](staged/erasure.risp) replays the entire dependent module, normalizes earlier box applications and erases the proof from both calls. This is the resulting ordinary Risp function.

```scheme
(def iterate-twice ((T0 Copy)) ((v1 T0) (v3 (Fn (T0) T0))) T0
  (invoke v3 (invoke v3 v1)))
```

The example instantiates `T0` at `U32`, starts at 40 and invokes an increment function twice. The result is 42. Generated names keep the original binder positions. Missing positions correspond to erased arguments.

- A proof-valued export becomes a nullary function returning `Unit`. Type-valued exports remain available as certificates only. Use `stage-contextual` to keep the proof for inspection or replay.
- The extractor removes propositions, predicates and evidence. Each retained type or indexed family uses one generic `Copy` representation across all its fibers. Function arguments are curried over the retained inputs. The [tests](tests/erasure.risp) exercise type families, proof arguments on callbacks, and forged evidence.
- Extraction rejects ambiguous proof/data sorts, higher-rank data callbacks and surviving lambda arguments it cannot represent. Risp checks the emitted definition again. The erased interface no longer checks logical preconditions at runtime. An ordinary Risp caller must respect those premises and the uniform representation of each family. A callback taking only proof arguments becomes its result value, so supply a proof-independent value in its place. Verification of a proof term does not establish correctness of the extractor itself.

### Direct computation without native staging

Use `map-contextual-direct` for a checked transformation and `contextual-direct` for its ordinary Risp source. The [direct backend](../../stdlib/cmtt/direct.risp) turns each box into a function and each substitution into a call. Risp checks every function, including unused helpers. Only the final function is public. This path uses neither a native staged module nor the `residual` command.

The [comparison tests](tests/direct_context.risp) check the existing [increment example’s LF theorem](../../examples/generated-inc.risp) against direct output, compare a three-step specialization with a native `fold-u32` including at wraparound, and generate a variable number of applications. They also check rejection of malformed, out-of-scope and ownership-violating programs.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" lf/library/examples/erased-context.risp
"$RISP" test lf/library/tests/multiple_contexts.risp
"$RISP" test lf/library/tests/erasure.risp
"$RISP" test lf/library/tests/direct_context.risp
```

### Nested phases and termination

Use `(contextual (phases N) (base ...) (emit name (inputs ...) result generator) ...)` for 1 to 128 build phases followed by runtime. The [nested example](examples/nested-context.risp) generates a generator. Phase 0 packages the count function. Phase 1 calls it with `#t` and `2`, then wraps an identity function three times. Phase 2 executes the resulting function. Calling `advance` with 39 returns 42.

Inspect the generated packages and export roots with the [Risp compiler driver](../../compiler/STAGING.md). The [phase API](../../stdlib/cmtt/phases.risp) exposes `inspect-phase` for one boundary and `inspect-phases` for the complete history and linked forms. Both share the evaluator's step budget.

```sh
target/debug/risp compiler/compile.risp lf/library/examples/nested-context.risp --producer declarations --phase 1
```

```scheme
(def declarations () () Datum
  (quote
    (contextual (phases 2) (base)
      (emit advance (U32) U32
        (glet count (Code (Bool U32) U32)
          (box ((enabled Bool) (n U32)) U32 (if enabled (add n 1) 0))
          (box () (Code (U32) U32)
            (fold-u32
              (clo ((enabled Bool) (n U32)) U32 count ((n 2) (enabled #t)))
              (prev (Code (U32) U32)
                (contextual (emit identity (box ((x U32)) U32 x))))
              (box ((x U32)) U32
                (add 1 (clo ((x U32)) U32 prev ((x x))))))))))))
```

- `box` moves forward one phase into a fresh context. A generator of a generator must return a closed box with no parameters at every intermediate boundary. The final box takes the declared runtime arguments.
- `(clo context result producer substitution)` moves back one phase to compute the producer. The named actuals belong to the caller's phase. The labels come from the written interface and determine argument order. Producer types agree positionally with that interface. Use `lift` to turn a scalar into a nullary box.
- An embedded ordinary `(contextual ...)` contributes its emitted box as a value. It can use `letbox`, `ctx-lam` and `ctx-app`. Its local emit introduces no new public function. Use the [box visitors](#contextual-staging) on these modules before embedding them.
- The API also accepts a structured `(staged N (base ...) (emit ...)...)` tree with the [kernel syntax](../../spec/risp-kernel-spec.md#s13). The [comparison suite](tests/phase_parity.risp) checks kernel examples and builds a native reference for the CMTT proof constructors. The proof loaders themselves run the CMTT evaluator.

**What terminates.** Given a finite syntax tree, the [build checker](../../stdlib/cmtt/phase-check.risp) permits immutable scalars, code values, scalar operations, conditionals, `glet`, `lift`, quotation, substitution and `fold-u32`. A fold iterates over a fixed unsigned count. No build expression can call itself, a host operation, an arbitrary callback or a runtime definition. The [template checker](../../stdlib/cmtt/phase-core.risp) uses ordinary Risp calls to check ownership in every template, even in a discarded branch or a fold with zero iterations.

The [evaluator](../../stdlib/cmtt/phase-eval.risp) installs closed packages only after constructing their dependencies. Each slot refers to an earlier package. Every evaluation and quotation visit spends one tick before descending. The remaining budget passes through calls, nested folds, all exports and successive phases. A fold checks that at least one tick per iteration remains before starting. `contextual-bounded` accepts an explicit `U32` budget. The structured staging functions also take an explicit budget. The evaluator caps the budget at 1,000,000 visits, with at most 128 phases and 96 active package calls. `contextual-residual` and `contextual-direct` default to 1,000,000 ticks for phased modules. Tick exhaustion returns `CMTT build budget exhausted` without a partial program. Source-backed errors may include a byte range. The [boundary tests](tests/phase_budget.risp) check exact budgets and the maximum unsigned count.

The guarantee covers evaluation of structured generators. It assumes sufficient interpreter resources. The budget measures evaluator visits, excluding parsing, static checks, linking and underlying interpreter costs. An ordinary producer passed to `read-contextual`, a visitor and the resulting runtime program can still recurse or perform I/O. Dependent proof replay is separate and `contextual-bounded` rejects dependent modules.

**Compatibility.** The [linker](../../stdlib/cmtt/phases.risp) emits base definitions, one helper per reachable package and public wrappers. It checks the resulting ordinary Risp module with `risp check`. No native `staged` module or `residual` command is executed on this path. The module uses `export` to hide helpers. For a complete file with inline `lf` blocks, use [`cmtt-prepare`](../../stdlib/cmtt/README.md#whole-program-preparation). It reserves helper names against all proofs and replays the blocks together with the native LF checker before returning a program. The [structured result](../../stdlib/cmtt/README.md#structured-results) includes residual definitions, public names, original source spans, generated calls and phase snapshots. The [preparation report](../../stdlib/cmtt/README.md#diagnostics) adds structured diagnostics. Native compiler metadata remains separate. The [parity tests](tests/phase_parity.risp) compare public interfaces, results and rejections. They do not establish general equivalence.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" lf/library/examples/nested-context.risp
"$RISP" test lf/library/tests/nested_context.risp
"$RISP" test lf/library/tests/phase_budget.risp
"$RISP" test lf/library/tests/phase_parity.risp
```

## Find a lemma

The table uses mathematical shorthand. Follow the file links for exact types and argument order.

| File | What it provides |
| --- | --- |
| [core.risp](core.risp) | `Prop`, `Holds`, `Sort`, `El` and four proofs without assumed rules. Use `imp-id`, `imp-const`, `imp-trans` and `forall-map` for functions between proofs. |
| [rules.risp](rules.risp) | The five proposition constructors `False`, `Imp`, `And`, `Or`, `Eq` and their eleven primitive proof rules. |
| [data/foundation.risp](data/foundation.risp) | The `_dTag` family and 22 fixed rules for the [datatype foundation](#datatype-foundation). |
| [connectives.risp](connectives.risp) | `and-elim`, `and-swap`, `and-assoc`, `and-map`, `or-swap` and `or-map`. |
| [logic.risp](logic.risp) | Definitions of `Not`, `True` and `Iff`. Proofs include `true-intro`, `not-intro`, `not-elim`, `absurd`, `double-neg-intro`, `contrapose`, `or-resolve-left`, `via`, `iff-intro`, `iff-forward`, `iff-backward`, `iff-symm` and `iff-trans`. |
| [equality.risp](equality.risp) | `eq-symm`, `eq-trans`, reverse substitution with `eq-subst-rev`, and congruence for unary and binary functions with `eq-congr` and `eq-congr2`. |

For a sort `A`, its elements have type `(El A)`. A proof of `x = y` has type `(Holds (app (app (app Eq A) x) y))`. In the [left inverse example](examples/left-inverse.risp), assume `g(f(t)) = t` for every `t` and `f(x) = f(y)`. Symmetry, congruence and transitivity give

```text
x = g(f(x)) = g(f(y)) = y
```

The second theorem specializes the first one to `g = f`. This proves every involution is injective.

## Quotients and classical reasoning

Import the functions you need from [axioms.risp](axioms.risp) and call them before loading your own proofs. Each function stages one theorem module and returns its named block in a `Result`. The four modules below add no global axioms. Pass native modules to `check-proofs` and universe modules to `check-universes`. In universe modules the CMTT constructor takes the theorem name, universe levels, statement and proof. Structures such as `Quot` are quoted Risp data.

| Risp function | Proof module | Inputs to the proofs |
| --- | --- | --- |
| `classical` | [Native classical lemmas](axioms/classical.risp) | Evidence of excluded middle for every proposition |
| `quotients` | [Native split quotients](axioms/quotients.risp) | A representative function and the laws used by each theorem |
| `universe-classical` | [Classical lemmas in universe mode](axioms/universe-classical.risp) | A proof of `Classical-EM` |
| `universe-quotients` | [Universe-polymorphic quotients](axioms/universe-quotients.risp) | A `Quot` record containing a carrier, operations and their laws |

```sh
target/debug/risp test lf/library/tests/axioms.risp
target/debug/risp test lf/library/tests/universe_axioms.risp
```

**Classical reasoning.** Introduce `em` as a local hypothesis. In native LF its type is `(Pi (p Prop) (Holds (app Classical-EM p)))`. In universe mode its type is `Classical-EM`. Use `(apply Classical-by-cases em p)` to split on a proposition, `(apply Classical-by-contradiction em)` to derive a contradiction from the negated goal or `(apply Classical-dne em)` for double negation elimination. See [Peirce's law](examples/classical.risp) and [the proof from absence of counterexamples](examples/universe-classical.risp).

**Native quotients.** For a split quotient, supply the projection `mk` from `A` to `Q` and a representative function `repr` from `Q` to `A`. The function `Quot-lift` evaluates `f` on the supplied representative. It requires proof that `f` identifies related elements. The computation theorem `Quot-lift-mk` uses `R (repr (mk x)) x`. Induction and pointwise uniqueness use `mk (repr q) = q`. The [pair example](examples/quotients.risp) projects onto the first field and chooses the pair `(x, x)` as a representative. The [quotient library](axioms/quotients.risp) also proves `Quot-kernel-iff` using factorization, without choosing representatives.

**Universe-polymorphic quotients.** The record `(apps (inst Quot u v) A R)` supplies classes in `Type u` and lifting into `Type v`. Its fields include soundness, a computation proof and induction into propositions. The library builds `uquot-equality`, a concrete instance for equality. The [examples](examples/universe-quotients.risp) prove that lifting a constant function yields a constant function and specialize the proof to this instance. The [combined example](tests/fixtures/universe-axioms.risp) takes both the record and excluded middle as arguments.

### Explicit native postulates

When a proof needs global excluded middle or general quotients, the **separate** native LF signatures [assume-classical](axioms/postulates/classical.risp) and [assume-quotients](axioms/postulates/quotients.risp) supply those postulates independently. `Classical-em` can discharge the local `em` argument. `Quotient` works for an arbitrary relation and exposes a class map, soundness, lifting with a respectfulness proof, propositional computation and induction. It supplies no representative selector or general converse to soundness. Neither signature assumes choice or extensionality.

Only the `assume-*` functions supply optional rules. Each uses a [CMTT constructor](staged/constructors.risp) that takes the rule's name and type. Calling `classical` alone leaves the `em` hypothesis in place.

The [assumptions example](examples/assumptions.risp) contains a theorem using only excluded middle, a theorem using only quotients and a theorem using both. Its `proof` function stages those declarations. This client imports them and supplies both assumptions explicitly.

```scheme
(import "lf/library/axioms.risp" classical assume-classical assume-quotients native-source)
(import "lf/library/examples/assumptions.risp" (proof as client-proofs))

(def example-source () () (Result (List Json))
  (begin
    (let-ok lemmas (classical))
    (let-ok em (assume-classical))
    (let-ok quot (assume-quotients))
    (let-ok proof (client-proofs))
    (native-source (list (Pair String Json) lemmas em quot proof))))
```

`native-source` assembles the ordinary foundation and expands the supplied modules into a `(List Json)` of blocks. It performs no proof checking or rule filtering on these inputs. For in-memory checking import `verify-module` from [native.risp](native.risp) and call `(verify-module "assumptions" blocks)` on the result. This checks proofs relative to **all** included rules. The verification functions in `proof.risp` reject handwritten rules, including these two optional signatures.

```sh
target/debug/risp lf/library/examples/assumptions.risp | target/debug/risp check --json -
```

To audit the same expanded blocks, import `native-assumptions` from [axioms/report.risp](axioms/report.risp). It returns a JSON value in a `Result`. The `rules` map labels each included rule by its full parsed declaration. The `theorems` map groups transitive dependencies from both types and proofs into `core`, `standard`, `classical`, `quotients`, `propext`, `funext`, `choice` and `other`. For example, `Classical-dne` has an empty `classical` list because it takes a hypothesis. The specialized theorem `double-negation-elim` lists `Classical-em`. This inspection is separate from proof checking. The [audit fixture](tests/fixtures/axioms.risp) includes a theorem that uses a quotient only in its statement and a second theorem with a local binder named `Classical-em`. The local binder contributes no axiom dependency.

## Extensionality and classical choice

Use [axioms.risp](axioms.risp) to load any of these libraries independently. The ordinary modules take the principles as explicit arguments. They introduce no global axioms. A native LF client can import a separate signature to discharge a premise globally. Each `assume-*` function loads only the named signature. None of the three imports excluded middle or quotient rules.

| Principle | Native lemmas | Universe lemmas | Optional native postulate |
| --- | --- | --- | --- |
| Propositional extensionality | [`propext`](axioms/propext.risp) | [`universe-propext`](axioms/universe-propext.risp) | [`assume-propext`](axioms/postulates/propext.risp) |
| Function extensionality | [`funext`](axioms/funext.risp) | [`universe-funext`](axioms/universe-funext.risp) | [`assume-funext`](axioms/postulates/funext.risp) |
| Classical choice | [`choice`](axioms/choice.risp) | [`universe-choice`](axioms/universe-choice.risp) | [`assume-choice`](axioms/postulates/choice.risp) |

**Propositional extensionality** turns a proof of `p ↔ q` into equality of the propositions. Native LF's built-in `Eq` is for elements of a sort. For propositions and functions the libraries use Leibniz equality, which lets you transport evidence through any predicate on the objects being compared. Given an equivalence `h`, `(apps propext p q h C hp)` transports `hp` from `C p` to `C q`. [A native example](examples/propext.risp) replaces `p ∧ True` by `p` under an arbitrary predicate. [The universe example](examples/universe-propext.risp) takes an explicit `Propext` argument.

**Function extensionality** turns pointwise equality into equality of whole functions. Given `same` proving `f x = g x` at every input, `(apps funext A B f g same P pf)` transports `pf` from `P f` to `P g`. The [native example](examples/funext.risp) applies this to a left inverse. In universe mode `(inst Funext u v)` covers dependent functions with domain in `Sort u` and fibers in `Sort v`. See [uniqueness of sections](examples/universe-funext.risp) and [set extensionality](examples/universe-set-ext.risp). The latter combines the two extensionality hypotheses to turn equivalent membership at each element into equality of predicates.

**Classical choice** selects a witness from evidence of existence. In native LF, `Classical-choose A P ex` returns an element and `Classical-choose-spec A P ex` proves that this exact element satisfies `P`. These are two rules in one signature. The evidence `ex` eliminates a witness into any proposition. The [standard Exists example](examples/choice-exists.risp) obtains it from `exists-elim` in [quantifier-base.risp](std/quantifier-base.risp). The [surjection example](examples/choice.risp) uses a selector and its law to construct a right inverse.

In universe mode, `(inst Choice u)` is a function taking `A : Sort u` and a proof of `Nonempty A` to an element of `A`. For `A : Type u`, supply `(inst Choice (succ u))`. The library derives `choose` and `choose-spec` by selecting a witness paired with its proof in `Choice-Subtype`. The [universe example](examples/universe-choice.risp) selects a preimage of each output using `choose-family`. There is no computation rule prescribing which witness is selected.

### Run and inspect a native example

The [Risp client](examples/principles.risp) explicitly imports the three signatures and emits ordinary LF. Run it from the repository root with the existing interpreter.

```sh
target/debug/risp lf/library/examples/principles.risp | target/debug/risp check --json -
target/debug/risp test lf/library/tests/principles.risp
target/debug/risp test lf/library/tests/universe_principles.risp
```

The four theorems in this module show how assumptions accumulate. Import `native-assumptions` from [axioms/report.risp](axioms/report.risp) and pass the expanded blocks to inspect each theorem. These are the additional rules used beyond the ordinary core.

| Theorem | `choice` | `funext` | `propext` |
| --- | --- | --- | --- |
| `chosen-copy` | `Classical-choose` | — | — |
| `chosen-copy-spec` | `Classical-choose`, `Classical-choose-spec` | — | — |
| `copy-observation` | Both choice rules | `funext` | — |
| `copy-specification` | Both choice rules | `funext` | `propext` |

## Reuse and assumptions

[The native proof library](proof.risp) stages the [fixed foundation](#the-native-proof-foundation), appends your modules in order and expands tactics. The [native interface](native.risp) checks token boundaries before encoding the trees and passing LF to `risp check --json -` in memory. A native diagnostic names the module or expanded theorem and gives a position in the generated LF. This position can differ from the location in the original Risp or plain LF file. Names must be unique across the combined input.

[rules.risp](rules.risp) and [data/foundation.risp](data/foundation.risp) are the only default sources of assumed rules. Equality assumes reflexivity and substitution. The verification functions reject handwritten `rule` declarations in the derived files and your proofs. Use a `Pi` binder to state a local hypothesis.

- Strict checking compares every expanded rule's name and parsed type with the fixed foundation. It rejects additional rules even when no theorem uses them. Use `proof-source`, `proof-audit` or `check-modular` for this guarantee.
- `proof-audit` passes verified blocks directly to [`audit-json`](audit.risp), which follows references in types and bodies, respecting local binders. Each entry maps a theorem to its transitive LF rules. An empty list means no LF rule dependencies. The list excludes the checker, opaque family declarations and the interpretation of the rules.
- The [staging library](stage.risp) transports named syntax trees. Use the same verification functions on the imported list as you would on locally written declarations.

Lean is used separately for [verification of Risp and its LF model](../../spec/risp-kernel-spec.md#mechanized-scope). See [kernel §23](../../spec/risp-kernel-spec.md#declarations-and-checking) for the LF syntax and checking rules.

## Program contracts

Run a contract module from the repository root to check its default program. Pass another program path to check a different implementation against the same claims.

| Contract | Default program | Checked property |
| --- | --- | --- |
| [word-contract.risp](../contracts/word-contract.risp) | [word-property.risp](../word-property.risp) | `twice-plus-one` computes `2*x + 1` with wrapping word arithmetic. |
| [write-text.risp](../contracts/write-text.risp) | [write-text.risp](../write-text.risp) | `save` writes its second argument to the path in its first argument. |
| [writer-factory.risp](../contracts/writer-factory.risp) | [factory-io.risp](../../examples/factory-io.risp) | Creating a writer logs once. The returned function writes its input to the captured path. |
| [file-write.risp](../contracts/file-write.risp) | [file-write.risp](../file-write.risp) | `save-note` and `note-writer` construct the stated destinations and contents. |

```sh
target/debug/risp lf/contracts/file-write.risp
target/debug/risp lf/contracts/word-contract.risp --json lf/word-property.risp
target/debug/risp lf/contracts/writer-factory.risp --emit
target/debug/risp test lf/library/tests/contracts.risp
```

Each module exports `declarations`, `proof` and `main`. The `proof` function uses `stage-definitions` to produce one named LF block as a `(Pair String Json)`. In the file-write example, `(str separator)` and `(str prefix)` refer to string values supplied by `bind-literals`. These values stay in the tree as data. [`emit-contract`](native.risp) quotes and escapes each value as one literal when preparing LF for `risp prove` or `--emit`. The contract specifies the strings independently of the program.

The [contract runner](contract.risp) passes the generated LF to `risp prove` in a temporary file and removes the file after the check. It checks the public program without executing its writes. The contract has its own signature. It cannot rely on program-local proofs, the proof library's default rules or optional postulates. The [core test](tests/library.risp) also checks `imp-id`, `imp-const`, `imp-trans` and `forall-map` this way.

Use `--emit` alone to inspect the generated LF without verifying it. Diagnostics for the generated block refer to positions in that output. For the native `risp prove PROGRAM CONTRACT.lf` interface, supply plain LF. To select a different existing interpreter for staging and checking, set `RISP` to its executable path.

The [contract tests](tests/contracts.risp) show how to import a module's `proof` and call `(prove-contract program file json)`. The result contains the native exit status and a pair of output streams. Check that status even when the process itself launched successfully.
