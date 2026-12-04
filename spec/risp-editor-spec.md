# Risp

## Editor specification • Draft 0.9

Selecting a hole shows its expected type, the names available at its stage, and the ownership obligations an answer must satisfy. An editor can fold or annotate explicit source while retaining the exact tree. When a frontend offers an abbreviation, the user can inspect its expansion and follow each generated occurrence back to its source.

The editing operations act on draft trees. In an LF block, a type hole expects a well-formed LF type, and a term hole expects evidence of its displayed type in the local proof context. Selecting the application `(app h 41)` in `specialize-at-41` can show the type of `h` and the substitution that specializes its result. Selecting the conclusion of `inc-at-41` can show the concrete function and input that its evidence replays. A replay about a staged export stays pending until the checked residual is available. A completed edit goes through the same preparation and proof checks as a source file. [Kernel §23](risp-kernel-spec.md#s23) · [Interpreter §19](risp-interpreter-spec.md#s19)

<a id="s21"></a>

### 21. Interaction holes and decisions

An interaction hole marks a specific decision in a draft Risp program. A programmer can inspect its goal, enter a tentative answer, ask for a derivation or an AI suggestion, and refine it into smaller goals. Agda’s Emacs mode gives each interaction point a number. A programmer can inspect the local context, supply a term with *give*, or create subgoals with *refine*. Risp also records ownership obligations and the phase in which the answer must make sense. [Agda, interactive holes](https://agda.readthedocs.io/en/latest/getting-started/a-taste-of-agda.html#holes-and-case-splitting) · [Agda, Emacs mode](https://agda.readthedocs.io/en/latest/tools/emacs-mode.html)

#### Draft trees and their goals

The editing interface takes a finite syntax tree. Extend each type production with a type hole, and each ordinary, build or restricted constant expression production with an expression hole. A hole inherits that position’s admissible grammar. For example, a scalar type position in `lift` admits exactly the scalar types of [Kernel §13](risp-kernel-spec.md#s13). Inside a phase-`i` code type, its input and output type positions belong to phase `i+1`. A constant initializer in a view admits the constant expressions of [Kernel §3](risp-kernel-spec.md#s3). Places, statements, binder names, field indices and phase depths retain their existing productions. The operand of `quote` is an opaque datum. A symbol inside it creates no goal.

Write `□ᵀ(h)` and `□ᵉ(h)` as mathematical notation for the two draft-tree nodes. These nodes belong to the editor’s draft tree. Their concrete source spelling is still open. Each occurrence has its own identity `h`. Two holes may have the same display label and different scopes. Their constraints can still depend on one another. Scratch text or a suggested replacement belongs to the interaction state until it is adopted.

**Proposed spellings.** `meta?` would mark an open type or expression, including a proof term in an LF block. `guess!` would ask the editor to try an automatic derivation for the selected goal. In this draft, a hole is an editor tree node and search is an editor operation. Both proposed spellings give `ReadError` under [Kernel §2](risp-kernel-spec.md#s2).

For a draft `P = C[□(h)]`, inspection returns the occurrence and its enclosing context `C`. It records the hole’s sort, phase, in-scope type and term binders, bounds, and expected type or outstanding type equations. For an expression it also reports established initialization and live-loan facts and the obligations imposed by the surrounding continuation. Some of these facts can depend on other holes. Report the dependency or leave the fact open. In particular, an unknown expression in an earlier argument can consume an owner needed by a later argument. The whole call and its continuation participate in checking the answer.

`inspect(P)` enumerates goals in source-tree order. Its traversal enters all executable syntax, including unselected branches, unused definitions, and future code templates. In a splice the producer and actual arguments have the different phases specified in [Kernel §13](risp-kernel-spec.md#s13). An editor can display a saved suggestion for a hole only in the corresponding revision and scope, or recheck it against the current occurrence.

#### Give, refine, and prepare

| Operation | Meaning |
|---|---|
| `give(P,h,a)` | Replace this occurrence with the proposed hole-free fragment of the required sort. Resolve names in the occurrence’s lexical and phase context. Check the surrounding program, including obligations after the replacement. |
| `refine(P,h,F)` | Insert a fragment with fresh holes at selected positions and compute the new goals. A refinement can establish a constructor or a control-flow structure while its operands are still open. |
| `prepareDraft(P)` | For a well-formed draft with at least one hole, return `Incomplete(goals, diagnostics)` before executing any generator. For a hole-free tree, apply [Interpreter §19](risp-interpreter-spec.md#s19) from its parsed-tree boundary. Only that route can yield `Ready`. |

For a tree supplied directly to the editor, every identifier atom, including a quoted symbol, must have a spelling admitted by [Kernel §2](risp-kernel-spec.md#s2). A malformed tree, an invalid identifier atom or an independently unresolved binder gives `FrontError` at this tree boundary. A diagnosed contradiction in the written syntax can be displayed alongside remaining goals. In either edit operation, reject a proposed fragment that contradicts an established obligation. If obligations still depend on open goals, report them as pending. Filling the final hole requires the ordinary complete static check, including the checks on all written staged bodies. Editing operations themselves do not execute build or runtime code. Arbitrary scratch input may be displayed while a proposed edit is being checked.

For example, at a goal of type `Pair U32 Bool`, `pair` is the unique *value-constructor head* for that type. Refining to `(pair □ᵉ(left) □ᵉ(right))` produces a `U32` goal and a `Bool` goal. Neither component has been chosen. The two goals are checked in evaluation order, so completing the left one can affect which owners are available to the right one.

#### What “unique” means

Fix a draft revision, a hole `h`, a candidate domain `U` and an equality `≈` on that domain. A domain can be the full set of well-scoped fragments of the required sort, or a particular finite set under consideration. Use structural type equality up to renaming as in [Kernel §4](risp-kernel-spec.md#s4) for type answers. For expression answers, syntax up to consistent binder renaming gives one explicit criterion. A policy using another criterion must identify it and justify claims about equality or distinction under it. A unique constructor head, a unique completed expression, and a unique returned value are different questions.

Let `Good(Q)` mean that the complete, hole-free program `Q` passes all applicable source checks of [Kernel §§3–6](risp-kernel-spec.md#s3) and [Kernel §13](risp-kernel-spec.md#s13), together with the checks of [Kernel §23](risp-kernel-spec.md#s23) when it contains proof declarations. A completion `σ` supplies a well-scoped, hole-free fragment to every hole in the draft. Project the accepted joint completions onto the selected hole.

```text
S(P,h,U,≈) = { [a]≈ | a ∈ U and there exists σ
                         with σ(h) = a and Good(σ(P)) }
```

| Evidence | Justified claim about this domain |
|---|---|
| `Unique(a)` | There is a checked completion using `a`, and every admissible answer is equivalent to `a`. A derivation or exhaustive check must justify the second premise. |
| `Multiple(a,b)` | Two checked completions provide inequivalent answers for `h`. |
| `Impossible` | A contradiction or an exhaustive argument establishes that `S` is empty. |
| `Unknown` | The available evidence establishes none of the three cases above. Listing candidates, timing out, or finding only one answer in a partial search does not establish uniqueness. |

Every claim carries its domain, equality and draft revision. Uniqueness among three suggestions applies only to that set. A constraint forcing a type establishes *at most one* type until existence is also witnessed. The same program can therefore have a provably unique answer for one hole and several valid answers for another.

#### Choosing who acts

A resolution policy takes the current goal and its evidence and determines who may propose an answer and who may adopt it. It may use the goal’s label, sort, stage, ownership obligations and resolution status. Derivation, AI and human input are available on either sort of hole. The independent Risp checker validates every adopted answer. The policy is an input to the editor. Preparing a program never asks an AI or a person to choose a result.

Requesting a derivation at a hole runs the selected search procedure in the goal’s scope and phase. A candidate is checked in the enclosing program. The resolution policy governs adoption. Exhausting a search budget can leave the goal open. For example, both `(by-run inc 41 32)` and `(by-run inc 41 64)` check the return claim in `inc-at-41`. Their bounds distinguish the proof terms under [Kernel §23](risp-kernel-spec.md#s23), even though both replays return 42.

One possible policy uses a derivation to fill a forced type, asks an AI to propose terms for a behavioral choice, and gives a human the decision. Another delegates that particular choice to an AI and permits it to adopt any checked completion meeting the project’s criteria. A programmer may also finish the hole directly. A successful delegated choice is recorded as a *selection*. A uniqueness claim additionally requires the evidence defined above. A policy requiring uniqueness keeps the goal open while that evidence is missing. An impossible goal calls for a change to the surrounding constraints or to the specified candidate domain.

#### Worked decision

In the following *draft tree*, use the standard library procedure `spine`, which counts cons cells along a borrowed tail. Its definition and public contract appear in [Standard library §24](risp-standard-library-spec.md#s24). The two square markers show interaction points.

```text
(def inspect () ((xs Datum)) □ᵀ(result)
  (begin
    (let n U32 □ᵉ(measure))
    (pair n xs)))
```

The final pair forces `result` to be `(Pair U32 Datum)`. Filling `measure` with `0` witnesses existence, so the type answer is unique under structural type equality. For `measure` the expected type is `U32` and the final pair needs `xs` initialized on every path that reaches it. Both `0` and `(spine (share xs))` check. On a one-cell list they produce counts 0 and 1, respectively, with the original list returned in both cases. Thus even a criterion comparing observable results distinguishes these two completions. The proposed fill `(begin (drop xs) 0)` fails at the later use of `xs`. Its local result type alone cannot justify adoption.

**Safety of completion.** A hole-free draft uses the judgments of [Kernel §§3–7](risp-kernel-spec.md#s3) and [Kernel §§13–16](risp-kernel-spec.md#s13). Once [Interpreter §19](risp-interpreter-spec.md#s19) accepts it, the progress, preservation and ownership theorems apply irrespective of who provided its fragments. For an open draft, compose a completion of the new subgoals with the fragment inserted at `h`. This gives a completion of the previous draft with the same complete tree, up to fresh binder names. Refinement can narrow the set of programs while increasing the number of visible goals. `Incomplete` is an editing outcome and contributes no transition to the runtime machine.

<a id="draft-interchange"></a>

#### Saving and reopening draft goals

The experimental `risp-draft/1` JSON profile assigns each snapshot a document UUID, revision, next unused hole ID and a tree of source forms. Type and expression holes have structured nodes and distinct IDs. A copied independent hole receives a new ID. An occurrence moved by an edit retains its identity. The writer preserves the high-water mark for allocated IDs. Quoted data contains only reader atoms and lists.

On reopening, reconstruct binder identities, stage and expected type information from the saved tree. A splice producer returns to its earlier phase, while the actual arguments stay at the stage of the splice. Derived facts, loan states and source locations are recalculated or rechecked against the current snapshot. A suggestion records the document identity and fingerprint of the complete base revision. Detect stale suggestions even if two branches use the same numerical revision. A completed profile tree requires normal kernel preparation before it can run.

The companion editor reconstructs contexts for ordinary definitions, view constants, nested stages and LF declarations. Its preparation command submits closed expansions to the Rust interpreter. Its optional external rules are selected at explicit tree paths. The wire profile introduces no Risp source keyword. [Draft interchange format and worked example](risp-draft-interchange.md)

<a id="s22"></a>

### 22. Reading an expansion across stages

Suppose a reader selects a hole under a future function with parameter `x`. Can the answer mention `x`? The expanded syntax identifies which binder and which phase govern that position. Here the *staged kernel* is the explicit language containing `code`, `splice` and `lift` ([Kernel §13](risp-kernel-spec.md#s13)). The *runtime core* is the language of functions the build emits ([Kernel §§3–7](risp-kernel-spec.md#s3)). A single-stage program can be written directly in that core.

| Operation | What a reader can inspect | What happens |
|---|---|---|
| Display an explicit Risp program | The same syntax tree, with optional folding or annotations | Layout changes. Binder identities and holes are the same. |
| Expand an optional surface form | Its rule and the resulting explicit kernel tree, including inserted binders and every occurrence of each operand | Replace syntax according to the rule. Direct Risp has the identity expansion. The two illustrative rules below introduce no Risp keywords. |
| Build a closed staged program | The checked staged tree, the producers run at each build phase, and the ordinary core functions they emit | Execute the build phases of [Kernel §§13–15](risp-kernel-spec.md#s13). A trace can now show which producer supplied a literal or a function. |
| Check an LF theorem about an export | The LF goal, its proof term and the resolved definition in the emitted core | Check the proof against this build. A change to the function body can invalidate a previously checked return claim ([Kernel §23](risp-kernel-spec.md#s23)). |
| Invoke an export | The emitted function, its arguments and its result | Execute the ordinary core according to [Kernel §7](risp-kernel-spec.md#s7) and [Interpreter §19](risp-interpreter-spec.md#s19). |

For instance, folding the else branch in the display of `(if b e (unit))` keeps that branch in the very same tree. A reader can reveal it in place. For a genuine abbreviation, the reader needs the expansion rule to find the corresponding kernel nodes.

#### One hole at two possible phases

For illustration, let an external notation display an earlier Risp draft's abbreviation `(persist B E)`. Its one-step expansion is `(splice () B (lift B E))`. The following is the explicit staged tree. In the diagrams `□h` marks one expression hole in the editing interface of §21.

```text
(staged 1
  (base)
  (emit add-offset (U32) U32
    (glet k U32 4
      (code ((x U32)) U32
        (add x (splice () U32 (lift U32 □h)))))))
```

| Position selected by the reader | Phase and available local | Consequence |
|---|---|---|
| The `x` operand of `add` | Runtime phase 1. The parameter `x : U32` is in scope. | A hole placed here accepts `x`. Writing `k` directly here is a wrong-phase reference. |
| The operand `□h` of `lift` | Build phase 0. The enclosing `splice` checks its producer one phase earlier. The local `k : U32` is in scope. | Both `k` and `0` are valid fills. Writing `x` here gives `FrontError` even though `x` has the expected type. |

Follow the source decision `give(h,k)`. The build binds `k` to 4. While constructing the future function it evaluates the splice producer once. The `lift` packages the scalar 4 as a nullary function. The `add` and its use of the parameter survive into the emitted program. [Kernel §15](risp-kernel-spec.md#s15) yields the following ordinary core, shown up to consistent renaming of fresh identifiers.

```text
(def literal-four () () U32 4)
(def add-body () ((x U32)) U32 (add x (literal-four)))
(def add-offset () ((p U32)) U32 (add-body p))
```

Only `add-offset` is exported. Invoking it on 10 returns 14. Choosing `0` at the same hole would emit a literal 0 and return 10 at that input. This pair of observations witnesses a genuine choice. If the same splice were placed beneath a future `if`, constructing its template would still evaluate the producer. The runtime condition controls the later call to the generated helper ([Kernel §15](risp-kernel-spec.md#s15)). In `(quote (persist U32 k))` the operand is a list of three symbols. Its contents create no binder use, interaction hole or expansion step.

#### One source decision with two ownership checks

Consider a second external rule, `(repeat-pair E) ↦ (pair E E)`. Its written operand occurs twice after expansion and the core evaluates both occurrences from left to right. Compare two answers for one source hole in a function with owned parameter `xs : Datum` and result type `(Pair Datum Datum)`.

| Answer at `(repeat-pair □h)` | Expanded expression | Checker result |
|---|---|---|
| `xs` | `(pair xs xs)` | The first occurrence moves `xs`. The second reads the moved owner and gives `StaticError`. |
| `(quote ())` | `(pair (quote ()) (quote ()))` | Accepted. Each evaluation constructs its own owned empty datum. |

The two generated occurrences have distinct tree positions and the same source origin `h`. A single decision must satisfy both in their shared enclosing program. In the rejected case a reader can select the second occurrence to see the first move, then follow either occurrence back to the one editable source hole. In [Kernel §15](risp-kernel-spec.md#s15) a splice with one explicit actual instead passes that actual by value and evaluates it once per call. A reader can tell the evaluation count by inspecting the expanded form.

#### Contract for an expansion-aware viewer or editor

1. **Show one step and the complete expansion.** For the current revision retain a relation from source nodes to kernel occurrences, with the rule that created each template node. Support inspection in either direction, including a generated binder’s definition and each reference’s binding identity. On direct kernel input this relation is the identity. A viewer can implement this presentation without extending the language grammar. Racket’s Macro Stepper provides a precedent for inspecting successive expansions. [Racket Macro Stepper](https://docs.racket-lang.org/macro-debugger/index.html)
2. **Explain the goal at every occurrence.** Show the stage, visible binders, expected type and relevant ownership obligations from §21. A rule may copy or discard an operand. Show all copies, or explain which rule discarded it. If a choice of expansion rule depends on the contents of an open hole, mark the expansion as pending. A discarded operand and a pending expansion both need an explanation. Neither establishes a unique answer. Treat the operand of `quote` as data. Descend into `code` at the next phase and follow the separate producer and argument premises at `splice`.
3. **Apply an edit at its source.** For a surface tree `S`, rule set `R`, source hole `h` and answer `a`, the authoritative tree to check is `expand_R(S[h := a])`. Recompute affected expansions and check the enclosing program. Preserve the lexical identities of source operands and keep introduced binders hygienic. Substitution in an old expansion is a valid shortcut only when it yields that same tree up to fresh names. To classify a source decision by §21, range over joint completions `σ` of the source and test `Good(expand_R(σ(S)))`. One choice for `σ(h)` governs every occurrence it produces. A frontend that keeps a decision about a discarded fragment can record it separately from kernel goals.
4. **Trace the generated core.** After a successful build, associate a generated function, call or literal with the template and, where applicable, the splice and producer that supplied it. Several calls can refer to the same package. Building may visit only one branch of a build-time conditional. Mark which construction actually occurred. While a kernel goal is open, the viewer can show the expansion and the goal. A completed build supplies the actual residual tree and its provenance.

For example, selecting the residual literal `4` above can reveal the chain through `lift`, the selected fill `k`, and its build-time binding. Selecting the other operand of `add` leads to the runtime parameter. Work on *resugaring* studies a related reading direction by reconstructing surface evaluation steps from core steps. [Pombrio and Krishnamurthi, *Resugaring*](https://cs.brown.edu/people/sk/Publications/Papers/Published/pk-resuarging/)
