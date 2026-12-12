# Last-use ownership milestone

`last-use.risp` returns **3**. Moving its assignment immediately before its shared read, as in `write-before-read.risp`, gives **StaticError**. The handle has the same type and lexical scope in both programs. What changes is whether a future read needs the loan at the point of the write.

From the checkout root, run the following commands.

```sh
cargo tasks build-rust
target/debug/risp run ownership/last-use.risp last-use
target/debug/risp check ownership/write-before-read.risp
target/debug/risp tasks verify-models
```

The third command intentionally fails. The [model verifier](../tools/verify/models/owner.risp) uses the Z3 executable and the Lean version in `lean-toolchain`. The older `last_use.py` remains a standalone reference for the fragment described below.

## Executable fragment

Each file contains one nullary function returning `U32`. Its `begin` starts with one mutable word root initialized to a literal. A statement can issue one shared borrow of that root, bind an immutable word, assign the root, or touch the handle. Word expressions include word literals, owner and local reads, a load through the handle, and wrapping binary addition. The fragment accepts at most one issuance and uses distinct binder names. A source expression evaluates left to right. For assignment the checker places the write event after every event in the right-hand expression. Files outside these productions may receive `OutsideFragment`. The complete Risp kernel has additional forms and diagnostics.

The resolved instruction vocabulary is `literal`, `root`, `local`, `read`, `borrow`, `touch`, `add`, `bind` and `write`. Static checking records the word stack height, immutable local count and whether the handle has been declared. Each access requires a declared handle. Each local read requires a valid slot, and each operand operation must have enough words. The checked exit stack holds exactly one word.

For instruction `i`, compute `live[i]` backwards from `live[end] = false`.

```text
live[i] = usesHandle(i) ∨ (i ≠ borrow ∧ live[i+1])
usesHandle(i) = (i = read ∨ i = touch)
permitted(write, i) = ¬live[i]
```

## Safety statement and induction argument

For every finite straight-line instruction sequence in this fragment that passes the static rules, from an initialized word root, empty stack, no locals and no handle, each instruction can execute. Every local or stack read is in bounds. Every shared access refers to the same uninterrupted issuance. Every root write has permission at its program point. Execution ends with one 32-bit word. The theorem ranges over arbitrary numbers of statements, arbitrary word values and arbitrary local slots subject to the static checks.

The operational monitor starts a mathematical epoch at zero, copies it into the handle at issuance and increments it on every write. A stale or unissued shared access faults. An integer epoch distinguishes a write from no intervening write even when both store the same 32-bit word. For the argument, decorate each handle with a ghost copy of the root word at issuance. While the handle is live its epoch and snapshot must equal the current epoch and root word. Dormant handles may have old epochs. The monitor in `last_use.py` checks the epoch independently of the backward liveness computation.

1. **Scope of a live handle.** Induct backwards from exit. For each of the nine operations, if a live successor handle is declared there and the instruction is statically permitted, any live predecessor handle is declared at its point. In particular the initial point has no live handle.
2. **Initial state.** Static and dynamic stack heights, local counts and declaration state coincide. The equality requirements for a live handle hold vacuously.
3. **Every operation.** Induct forwards over the sequence. Assume the invariant, the static rule and the liveness equation for this instruction. The runtime stack and local accesses are defined, the write permission holds, and the next invariant follows. On a borrow, issuance captures the epoch and root. A read or touch requires the invariant of a live handle. On a permitted write, both incoming and outgoing liveness are false. The root may then take any 32-bit value.
4. **Return.** At exit, equality of static and dynamic heights and the single-word exit rule give exactly one result. All instruction operands and results are words by construction. Addition on this sort is total modulo 2³².

[The risp verifier](../tools/verify/models/smt.risp) generates a counterexample query for each local scope lemma and each preservation/progress step, plus the base and exit obligations. Its symbolic state uses unbounded integers for epochs, heights and indices and a 32-bit vector for each word. The value installed by a write ranges over all words, which covers every possible evaluated right-hand side. The checker’s instruction table supplies static stack effects. The verifier specifies dynamic accesses and updates separately. Arbitrary stack and local contents are abstracted away because safety depends only on their size and word sort. This check addresses the stated safety property, not the exact arithmetic results of every program.

## Lean model and source execution

[`Main.lean`](Main.lean) reads the original bytes, enforces the ASCII token grammar, resolves the root, handle, and local names, and emits the nine instructions. Both the checker and the evaluator in [`LastUse.lean`](LastUse.lean) accept arbitrary instruction lists. The checker annotates the list backwards with successor liveness and then checks heights, slots, handle declarations, and write permissions in a forward pass. The runtime stores the stack and locals as lists of actual words. A load or touch checks the handle’s epoch against the current epoch. A stale access, out-of-bounds index, or stack underflow can fail in the evaluator.

The theorem `last_use_prefix_safety` quantifies over every split of an accepted instruction sequence and every initial word. Running that prefix reaches a state whose actual stack, locals and handle permit the remaining instructions. If the handle is live at the split, it still carries the current root’s epoch and word. The theorem `last_use_safety` proves that running the entire accepted sequence returns a word. Their common single-step lemma is `step_safe`. The strict verifier checks the transitive axiom reports for all three theorems. Lean 4.32.1 lists `propext`, `Classical.choice` and `Quot.sound` for each.

From the repository root, `lake build` builds the executable. Run either source directly with `lake exe ownershipCheck ownership/last-use.risp` or `lake exe ownershipCheck ownership/write-before-read.risp`. The strict verifier builds the Lean model independently, then runs the source frontend on both files. The parser and lowering are exercised by those runs. The universal Lean proofs begin at resolved instructions.

### Rust trace validation

Use the following commands from the workspace root. The Rust command records the request, actual VM memory events and encoded return. The validator reads the original source to recover the initial word, function identity and instruction byte offsets. It checks each activation, path, event kind, observed tag, cleanup tag and the final word in order.

```sh
cargo run -q -p risp-interpreter -- trace ownership/last-use.risp last-use > /tmp/last-use.trace
lake exe ownershipCheck --validate-trace ownership/last-use.risp /tmp/last-use.trace
risp tasks verify-artifacts
```

The alternative `--validate-prefix` checks a trace ending at any observation boundary. The executable checker handles this ownership fragment’s nullary calls. Its return and prefix soundness lemmas in [Trace.lean](Trace.lean) relate each accepted observation sequence to a run of the independent Lean machine. The observation alphabet covers reads, loads, issues, touches, exchanges and replacement cleanup. Ordinary arithmetic is checked through the returned word. The conformance runner also tests a program with wrapping, two locals, and final use in the right-hand side of a write. Negative controls change individual fields, reorder events, truncate a claimed complete trace and replay another request. A saved wrong-root trace is in [conformance/traces](../conformance/traces/last-use-wrong-root.trace).

### General ownership lemmas

[FlowSafety.lean](FlowSafety.lean) treats resolved event graphs with arbitrary ground leaf addresses, multiple roots, nested pair projections, branches and joins. Its executable checker computes definite-initialization sets by intersection and verifies every access and outgoing edge. The theorem `checked_graph_safe` proves progress and preservation along every reached prefix of an accepted finite graph. Four compiled branch fixtures distinguish reading a disjoint field, reading a moved field, replacement of an incomplete pair and whole-root repair. The store tracks actual values and holes. Separate lemmas transfer dynamic overlap to static footprints and propagate a dispatch pin through preceding operand evaluation. The correspondence between Rust’s graph construction and these graph certificates remains an implementation proof obligation.

[Loans.lean](Loans.lean) computes backward loan liveness for arbitrary finite resolved graphs, checks permissions and dispatch pins, then verifies the solution at every node. Its independent dynamic monitor stores actual targets, invalidates overlapping descriptors at writes and preserves the writer’s own authority. For every reachable prefix of an accepted graph, all live descriptors still resolve within their footprint, every handle access and dispatch can execute, and any two distinct overlapping live authorities are both shared. Five compiled controls distinguish direct and authorized writes, exclusive reads, disjoint fields and pins that outlive argument evaluation.

[Cleanup.lean](Cleanup.lean) gives every datum node a ghost allocation identity. For every valid initial token partition, exchanging a replacement into the slot and taking any finite number of cleanup steps preserves exactly one owning or retired occurrence of each allocated token. The replacement stays installed throughout cleanup, including when the detached value contains holes or nested pairs and cons cells. A separate theorem proves cleanup reaches an empty worklist. The full evaluator uses the same cleanup function for its pending destruction queues.

### Typed calls and owner slots

[CallMachine.lean](CallMachine.lean) checks ground operand-stack bodies against the instantiated signatures from `CoreTypes`. Its independent control driver allocates continuation frames for direct calls, validates indirect function values, and retains caller operands and pinned shared addresses. For arbitrary recursion, `checked_control_prefix` gives a typed final value or another control step at every reached state. The quantified body-check premise covers every specialization reachable through a declared label. The module tests an indirect polymorphic identity, an invalid return type, a forbidden shared-formal function pointer, a pinned shared direct call and twenty nested recursive calls.

[OwnedStore.lean](OwnedStore.lean) models real partial owner slots and type-directed pair projections. `complete_access` proves that definite initialization of all selected leaves permits a typed read. `move_defined` proves that the checked move succeeds and leaves a hole at precisely its target. `projected_exchange_cleanup` connects typed nested field exchange to the ghost-token destruction machine, including intermediate cleanup states. [StoreSafety.lean](StoreSafety.lean) proves typed aggregate reads, stability of pinned targets under permitted updates, and driver preservation across checked disjoint heap exchanges.

[HostSafety.lean](HostSafety.lean) implements the portable request check and fresh decoding of finite host inputs. Each decoded position has a distinct root, including repeated occurrences of the same host value. The allocation theorem counts exactly one owning occurrence of every new datum token across detached operands and temporary roots, after the ground copy, move or share decision. Decoding checks symbol spellings inside arbitrarily nested datums. `portable_call_prefix` derives typed, structurally encodable returns or a next step for the checked ground control driver.

The Rust command `risp flow-graphs FILE` serializes each residual function’s actual initialization and loan graph as JSON. `lake exe graphCheck FILE` reads that data, validates table indices, computes both analyses independently and reports how many graphs passed. Run `risp tasks verify-artifacts` to recheck all eight §10 positive modules, the standard library and the first ownership example, as well as malformed or unsafe graph controls. Source-event lowering and flattening, correspondence between the marked ground slots and Rust runtime storage, and whole-program composition with every source construct still require refinement proofs.

### Ordinary source execution

The executable evaluator runs resolved ordinary source with an explicit operand stack, activation-scoped roots, projected addresses and field-level holes. View calls and borrowed datum matches retain their caller’s backing address. Each visit to a pending destruction queue is a separate transition. [CoreMachine.lean](CoreMachine.lean)

Theorems about these concrete transitions cover accepted host initialization, reads and nested moves, projected and whole-root exchange, cleanup, and simultaneous detachment at scope exit. `machine_pinned_target` proves that a permitted disjoint update preserves the denotation of a shared descriptor through its complete sequence of pair-field and datum-child selectors. The token invariant counts live slots, detached operands, deferred cleanup and retired identities. [MachineSafety.lean](MachineSafety.lean)

Direct and indirect dispatch preserve that invariant and all pre-existing roots, allocate distinct fresh callee storage, forward shared addresses and save the caller’s pending operands and continuation. `formal_bindings` gives the binding for each supplied argument. Run `lake build MachineFrames` to recheck these proofs. The universal source safety theorem still needs a preservation argument connecting every control state of this evaluator to its source program point and static environment. [MachineFrames.lean](MachineFrames.lean)

### Source control, frames and checked executions

For each accepted function, the generated control graph preserves all earlier instructions, argument order, match arms and lexical continuations. Both memory and loan analyses follow every finite path of its source control projection. For nested Boolean branches and projected reads, a concrete simulation proves that the ordinary evaluator takes the corresponding paths and can perform the selected reads. [Graph positions](../kernel/lean/GraphPositions.lean) · [Concrete simulation](BranchSimulation.lean)

A checked host request establishes the grounded parameter environment. Direct and indirect calls record the suspended caller, and frame exit restores older storage after each cleanup transition. The call-region proof connects actual argument order and held shared references to dispatch. The full-machine induction still has to supply these invariants at every reachable program point. [Function entry](FormalEnvironment.lean) · [Operand order](CallRegions.lean) · [Frame return](ReturnFrames.lean)

For an individual request, a bounded certificate checks every successive concrete state. For example, `lake exe coreCheck examples/increment.risp certify inc --steps 64 '(word 41)'` checks the transition sequence as well as root, reference, ownership and final interface invariants. Run it from the repository root. [Certificate checker and soundness](MachinePrefixes.lean)

## What was checked

Z3 4.13.3 returned `unsat` for all 20 negated obligations. Five weakened versions returned `sat`: dropping the write guard, omitting a use, capturing the wrong epoch on a borrow, weakening the add stack check, or omitting a local index bound. Running the reordered source with its guard deliberately disabled gave a concrete stale-read fault. A same-value write, a load in an assignment’s right-hand side, wrapping addition and a trailing touch are also covered by executable controls.

The universal implication is obtained by the two inductions above over the Z3-checked local lemmas. The solver, the formula generator, and correspondence of the evaluator with the symbolic instruction model remain trust boundaries. The frontend was exercised on the supplied source files. This is an SMT-checked induction for a one-handle fragment. Multiple roots, affine datums, disjoint fields, calls, staging and native Rust refinement remain outside this fragment.
