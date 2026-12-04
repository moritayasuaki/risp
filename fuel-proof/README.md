# Checking the replay-height theorem

For every **fixed finite successful derivation tree** `t` and natural fuel `k`, the bounded traversal finishes exactly when `k ≥ height(t)`. If it finishes at `k`, it finishes at every larger budget. The tree can have arbitrarily many children and arbitrary finite depth. For example, the children of a block are its statements and its result, in execution order.

Run `python3 check.py` in this directory with Z3 installed as a command or shared library. The script checks the eight obligations in [height.smt2](height.smt2) and confirms that two changes to the traversal produce real counterexamples. It uses only the Python standard library and Z3.

## Structural induction

`Tree` has one constructor, `node(Forest)`. Its children form an ordered list with constructors `nil` and `cons(Tree, Forest)`. The SMT file defines height and maximum child height by mutual structural recursion. Likewise `run` checks one charged node and `all-run` checks every member of a list. At zero fuel a node fails, while an empty child list succeeds. At positive fuel a node checks all its children with the predecessor. Looking at the next member of the child list costs no fuel.

Prove two statements simultaneously by structural induction on these mutually recursive datatypes. The tree statement combines `height(t) ≥ 1` with `run(t,k) ↔ height(t) ≤ k` for every `k ≥ 0`. The forest statement combines `maximum(fs) ≥ 0` with `all-run(fs,k) ↔ maximum(fs) ≤ k` for every `k ≥ 0`. The root or list constructor being proved is absent from its induction hypotheses.

| Constructor or consequence | Hypotheses given to the solver |
|---|---|
| Empty child list | Only nonnegativity of `k`. |
| Node, `k = 0` | The child list’s maximum is nonnegative. No hypothesis at negative fuel is needed. |
| Node, `k > 0` | Child-list range and its threshold property at `k−1`. |
| Nonempty child list | Head-tree and tail-list ranges and their respective threshold properties, **both at the same k**. |
| Monotonicity of tree and of forest | The just-proved threshold characterization at `k` and at the larger budget. |

These four constructor obligations and two corollaries are checked symbolically with arbitrary budgets and subtrees. Two further queries close the concrete lower boundaries used by the mutation controls. Each solver query asks for a counterexample. Unsatisfiability discharges that obligation under the displayed structural induction principle.

## Mutation controls

- A root with two leaf children succeeds at fuel 2. Charging the second sibling for fuel spent on the first makes this tree fail. The solver finds the counterexample after that change.
- A root with one leaf child fails at fuel 1. Passing the root's full budget to its child makes this tree succeed. The solver finds this counterexample as well.

The theorem presupposes a successful ordered derivation with the correct store threading and actual arm and call selections. Relating the operational Risp evaluator to those trees, ruling out faults, and proving source or native execution safe require separate arguments. An infinite execution has no finite successful tree to which this lemma can be applied.

## Executable rules and the continuation machine

From the workspace root, run `lake build Replay` to check the Lean semantics
and its axiom reports. Each charged rule can finish, fault, request a child
and resume with its answer, or take a finite uncharged administrative step.
The caller supplies the next child's store after the previous child returns.

`exact_threshold` proves the minimum sufficient budget for a successful
derivation. `machine_iff` relates such derivations in both directions to
finite returning executions on an explicit continuation stack. The executable
scalar instance covers word arithmetic, tests, mutable local slots, flat
blocks and recursive unary calls. `byRun_returns` connects a bounded public
word call to its machine result. `forever_times_out` establishes timeout for
every bound on the self-recursive example.

`lake build CoreEvidence coreCheck` builds the full evaluator and its connection to LF. The source checker retains quoted data, block boundaries, view initializers and the resolved callee of each direct call. The machine marks the charged children of each rule, applies the same ordinary transition for the store and operands, and completes cleanup before returning. `execution_iff_replay` proves that a finite machine execution reaching a complete post-state is equivalent to a replay with sufficient physical resources and derivation height. `replay_word_runs` identifies the host-driver result of an accepted word replay. `FullCore.checked_return` uses that result to interpret the LF return family.

`python3 -B conformance/core_execution.py` checks the published height table, staged wrapper and extended witnesses against Rust LF checking, then runs the §19 portable examples and all 1,212 depth-two ownership observations through Lean. For one request, run `.lake/build/bin/coreCheck fuel/extra.risp replay reborrowed 7 7` or `.lake/build/bin/coreCheck fuel/extra.risp run reborrowed '(word 7)'`.
