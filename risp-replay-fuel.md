# Risp — canonical fuel for LF return evidence

This supplement specifies the derivation height used by `(by-run f n k)` in Kernel §§7 and 23 and Interpreter §19. A checker must give the same proof verdict when it changes its stack representation, inlines a call, batches cleanup or traverses blocks differently. The measured tree is the evaluation of the checked residual core before such implementation transformations.

## The judgment

Let `Evalₖ(Q,S,E,a)` evaluate a charged node `a` of the checked residual module `Q` in the store and environment specified by the core semantics. A successful outcome carries the resulting state and the appropriate value, completed statement, prepared shared operand or view address. A charged node at fuel zero yields `timeout` before performing any of its operations. At fuel `k+1`, execute its ordinary semantic rule. Evaluate each child named below with fuel `k`. Thread the store, environments, operands and continuations from one child to the next in their specified order. Stop at the first timeout or fault. Every sibling starts with the same numerical fuel. The effects of completed siblings are visible to later siblings.

Equivalently, for a finite successful evaluation tree `D`, its minimum successful fuel is

```text
h(D) = 1 + max({h(d) | d is a charged immediate child of D} ∪ {0}).
```

This height depends on the actual branch selections, call targets and arguments. Static checking still visits every required branch. An empty child list gives height one. The height of a list of siblings is computed by the maximum regardless of the list’s length. No implicit sequence constructor, argument-list spine, closing parenthesis or function-definition node contributes height.

## Charged children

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

## Entry, staging and outcomes

For a well-formed LF replay, first establish that `f` is an eligible public owned `U32 → U32` definition in the exact checked module. Initialize the synthetic caller for `word(n)` by §19. The root of the replay tree is one direct call. Its children are **one leaf** representing the argument supplied from the synthetic caller and the actual residual body of `f`. Thus a returning eligible call has minimum fuel `1 + max(1, h(body))`. Complete callee and caller cleanup before returning the word. A private helper called by a staged export wrapper incurs its ordinary call and body nodes. Earlier builds, LF elaboration, converting LF indices and comparing proof terms are outside the replay tree. An optimized implementation must reproduce the outcome at the written bound on the specified residual.

| Outcome | Proof checker behavior |
|---|---|
| Returns word `m` at written `k` | Synthesize evidence for `Returns (core f) n m` with that bound. An incompatible expected result gives `StaticError`. |
| Reaches a charged node at zero | The written replay premise fails with `StaticError`. The underlying Risp function may terminate at a larger bound. |
| The checker exhausts physical resources before deciding the bounded replay | Report `Limit(proof)`. A limit while preparing the residual belongs to the phase performing that preparation. |
| A checked, eligible call reaches a semantic fault | Report an implementation defect under the source safety guarantee. |

Interpreter §19’s bounded public invocation counts elementary runtime steps, including cleanup. Its step bound and these heights have no common numerical scale. A divergent function can have safe finite prefixes while every finite replay times out. The mathematical fuel parameter ranges over naturals. LF source spells `k` as a `U32` numeral. A terminating computation whose height exceeds 4294967295 has no sufficiently large written `by-run` bound in this draft.

## Boundary cases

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

## Proof obligations

For any fixed finite successful ordered derivation tree `D`, bounded traversal succeeds exactly when `h(D) ≤ k`. Hence raising a sufficient bound preserves traversal success. The companion program `tools/verify/models/smt.risp` checks the tree and child-list cases of a simultaneous structural induction with Z3. It also checks monotonicity and boundary witnesses. Two mutations produce counterexamples when subtracting the first child’s cost from its next sibling’s fuel or passing the parent’s full fuel to a child. These results cover arbitrary finite tree sizes.

`fuel-proof/Replay.lean` proves that bounded evaluation succeeds exactly when a charged derivation fits the written height. `kernel/lean/CoreReplay.lean` instantiates these rules for the ordinary evaluator in `ownership/CoreMachine.lean`. The store, operands, call frames, view-local initializers and token cleanup all flow through that evaluator. For any complete post-state, `execution_iff_replay` relates a finite ordinary execution in both directions to a successful replay with sufficient physical budget and height. `exact_height` gives the threshold for a fixed successful derivation. `replay_word_runs` relates an accepted public word replay to a returning invocation of the host driver. The Rust and Lean implementations are compared on the same residual source by `tools/verify/artifact/machine.risp`.
