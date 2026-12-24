# Safe Rust compiler verification

Build the executable and the independent Lean translation validator from the workspace root.

```sh
cargo build --offline --locked -p risp-interpreter
lake build CompilerCheck
target/debug/risp emit compiler/examples/scalars.risp > /tmp/scalars.rs
.lake/build/bin/CompilerCheck module compiler/examples/scalars.risp /tmp/scalars.rs
```

The module check compares the complete Rust translation unit byte for byte, including the primitive helpers. It supports modules with owned or mutable scalar parameters, scalar literals, local reads, `add`, `is-zero`, `symbol-equal`, and `if`. A function can also return an owned `Datum` built from quoted finite trees, scalar-to-datum conversions, and arbitrarily nested cons cells. Scalar and datum-returning definitions can share a module. [Scalar example](examples/scalars.risp) · [Owned-data example](examples/construct.risp)

For each accepted definition, Lean relates evaluation of the rendered Rust expression to a path of the ordinary Risp machine for every matching input environment. The proof preserves the caller’s store, pending work and operand stack. For owned constructors, it also establishes the exact fresh source node identities and proves that erasing those identities gives the Rust result. [Scalar simulation](lean/CompilerProof.lean) · [Owned-data simulation](lean/CompilerDatum.lean)

Lean proves the complete §19 invocation theorem for both public scalar functions and public owned-datum constructors. The driver validates each host argument, allocates its backing root, and passes the value to the declared parameter. The proof constructs the matching Rust parameter environment, shows that the source machine returns the predicted value, and proves that both call frames have been removed at return. It covers zero or more formals, arbitrary valid symbol spellings, mutable scalar formals, and every runtime budget above the call’s finite cost. For constructors it also proves that every allocated node occurs exactly once in the returned tree, that the source and target have the same portable encoding, and that the final store is empty. [Invocation theorem](lean/CompilerInvocation.lean)

With the emitted scalar file from the first example, this command evaluates the checked target expression on actual Rust parameter slots and prints `(word 0)` followed by a newline.

```sh
.lake/build/bin/CompilerCheck predict compiler/examples/scalars.risp /tmp/scalars.rs score \
  '(word 4294967295)' '(word 1)' '(symbol high)'
```

For a constructor, generate the module and pass the same portable arguments to the predictor. The returned datum contains the host symbol, the wrapped word, and the quoted tail.

```sh
target/debug/risp emit compiler/examples/construct.risp > /tmp/construct.rs
.lake/build/bin/CompilerCheck predict compiler/examples/construct.risp /tmp/construct.rs packet \
  '(symbol external)' '(word 4294967295)' '(boolean #t)'
```

The `module` command also accepts the shipped `stdlib/core.risp`. Its dedicated validator compares the original source and all three complete emitted functions with the code rendered by a Lean model of Rust constructors, shared matches, and recursive child borrows. For every valid portable input, `checked_library` proves that `is-cons`, `spine` and `singleton-symbol` have the same target result as a complete source host call, including cleanup. The recursive case covers every finite tree, including improper tails, and uses wrapping 32-bit arithmetic. [Library compiler proof](lean/CompilerLibrary.lean)

For modules of unary U32 procedures, the `calls` mode checks a complete translation unit and evaluates its call graph with a target depth budget. It supports addition, zero tests, conditional branches, nested direct calls, and indirect calls through function items selected at run time. Recursive and mutually recursive cycles are allowed. Lean proves that every computed result agrees with the source host call, including argument binding, preservation of the caller’s operands and store, and frame cleanup. The proof also shows that an unconditional self call exhausts every finite evaluation budget in both models. A depth bound controls the target evaluation tree; the source interpreter counts individual transitions. [Call proof](lean/CompilerCalls.lean) · [Recursive example](examples/calls.risp)

```sh
target/debug/risp emit compiler/examples/calls.risp > /tmp/calls.rs
.lake/build/bin/CompilerCheck calls compiler/examples/calls.risp /tmp/calls.rs select-step --depth 64 '(word 4)'
```

This call returns `(word 0)`. At input four the caller chooses a function pointer and the selected function makes mutually recursive calls. The `spin` function in the same module illustrates the checked infinite self-call case.

A second mode validates one native return for any terminating portable call the ordinary Lean machine can check. Supply the exact stdout file from the standalone executable and the same arguments used to emit its wrapper. For staged programs, pass the prepared residual. The evaluator checks the host request and executes cleanup before comparing the output, including its final newline. For example, the following call wraps at the U32 boundary.

```sh
target/debug/risp emit examples/increment.risp inc '(word 4294967295)' > /tmp/increment.rs
rustc --edition=2024 /tmp/increment.rs -o /tmp/increment
/tmp/increment > /tmp/increment.out
.lake/build/bin/CompilerCheck return examples/increment.risp /tmp/increment.out inc '(word 4294967295)'
```

The output file contains `(word 0)` followed by a newline. The checker prints `verified`. The return validator can use `--steps N` to set the source execution budget. An exhausted budget gives `Limit(runtime)`. A successful check establishes one portable result for the supplied input. `risp tasks verify-native` also checks the generated staged example, the standard library and generic calls, and detects mutations to helpers, expression operands and observed output. [Proofs](lean/CompilerProof.lean) · [Validator](lean/CompilerCheck.lean)


## Programs with strings and I/O

The native backend represents a Risp `String` as an owned UTF-8 Rust string. In a module that uses host operations, generated functions take a mutable host argument and propagate I/O errors to the call wrapper. The interpreter and standalone wrapper share the same stream and file implementation. The wrapper sends diagnostics to stderr and exits nonzero on a host error. For an I/O-capable entry point returning `Unit`, stdout contains only what the program wrote. Lean checks monomorphic higher-order I/O translations and the release suite exercises them through both runtime implementations.

From the repository root, compile and run the greeting with these commands.

```sh
workdir=$(mktemp -d)
cargo build --locked --offline -p risp-interpreter
target/debug/risp emit examples/hello-world.risp hello > "$workdir/hello.rs"
rustc --edition=2024 "$workdir/hello.rs" -o "$workdir/hello"
"$workdir/hello"
```

A standalone executable can opt into cooperative cancellation. Pass `--cfg risp_trap_int` for Ctrl-C and `--cfg risp_trap_term` for SIGTERM on macOS or Linux. Either flag installs its handler before the program starts. With both flags, the signals share one pending notification. A call to `(signal-pending)` consumes that notification. By default the process keeps its usual signal disposition and an explicit poll reports a host error. Build the interrupt example from the repository root, run it, then press Ctrl-C and Enter.

```sh
workdir=$(mktemp -d)
cargo build --locked --offline -p risp-interpreter -p risp-signals
target/debug/risp emit examples/interrupt.risp interrupt > "$workdir/interrupt.rs"
rustc --edition=2024 --cfg risp_trap_int \
  --extern risp_signals=target/debug/librisp_signals.rlib \
  "$workdir/interrupt.rs" -o "$workdir/interrupt"
"$workdir/interrupt"
```

## Compile custom handlers

```sh
risp build examples/handlers.risp -o target/handlers
printf 'Ada\n' | target/handlers
lake build HandlerWellFounded HandlerInputExample HandlerIndirectExample HandlerLexExample HandlerSCTExample HandlerSCTFamily HandlerSCTPreservation HandlerSimulation handlerCheck
```

The executable prints `Hello, Ada`. [Native lowering](src/handlers.rs) gives each used operation a typed slot in a [per-invocation stack](src/handler-run.in). Dispatch runs the nearest matching clause outside its handler group. A fresh one-shot continuation delivers the reply to the suspended call. The stack is restored before the caller continues.

If a clause uses the result of `resume`, that result is the answer of the entire protected expression. The clause supplies a reply to the suspended operation first. Its remaining code runs when the expression returns, outside the matching handler group. With two operations tagged `A` then `B`, the newest clause runs first. The Lean example `Examples.lifo` checks the print order `body`, `B`, `A` and the final answer `bodyBA`. Examples also check that failure in the body or a later clause skips pending work, and that a clause can pass a closure to an outer handler of the same operation.

The [source transformation](../kernel/src/resumption.rs) lifts each suffix into a function of type `T → T`, where `T` is the answer type. In modules with a suffix, the [native runtime](src/deep-run.in) allocates a separate stack of these functions at each `handle`. The type of a stack is erased during dynamic dispatch because different handlers for the same operation may have different answer types. Registration checks the answer type, and the delimiter retains a typed reference for running the functions. A failure skips the remaining functions.

The Lake command above checks both the [tail-resume model](lean/EffectHandlers.lean) and the [deep handler proofs](lean/DeepHandlers.lean). In `Risp.DeepHandlers` the main results are

- `Clause.split_correct` proves that splitting a clause at its single `resume` preserves direct evaluation for every continuation. Earlier requests can bind local values. The remaining code receives those saved values and the resumed answer. `Clause.run_match` connects this result to the handler stack.
- `lowering_correct` and `dispatch_correct` relate scoped interpretation to a stack of handlers and pending work. Dispatch chooses the nearest match and restores suspended scopes on resumption.
- `handle_admits` and `handled_execution` bound host requests by the effect row, including clause effects before and after resumption. A closed row leaves no unhandled request. Both executions agree on replies, control events, results and final host state for the same initial state, including input, files and scheduled signals.
- `prefix_linearity` bounds each token to one resumption even in a partial trace. `normal_linearity` proves exactly one resumption per allocated token on successful return.
- `Tail.preserves_row` and `Tail.preserves_observations` show that using an identity function after a tail resume preserves the earlier model’s row derivation and complete report.

[HandlerComposition](lean/HandlerComposition.lean) starts with lexical clauses. `compile_correct` proves that splitting a clause preserves its direct meaning even when its prefix installs more handlers or calls a function. `compile_admits` checks the row under the same transformation. [HandlerRecursion](lean/HandlerRecursion.lean) proves agreement for every call depth and stability of all completed reports. [HandlerRanking](lean/HandlerRanking.lean) proves completion when every call decreases a positive rank. See [the proof scope](../spec/verification.md#user-defined-effect-handlers) for the relationship to production Rust.

The [translation checker](../tools/verify/artifact/README.md#handler-translation-validation) checks complete modules and scripts for callback factories, U32 answer transformations, captured writers, nested scopes, countdown producers and general recursive groups. It accepts a syntax-directed subset of the general model. The [validation theorem](lean/HandlerValidation.lean) relates each checked entry's direct source meaning to its compiled frame semantics. Use `handlerCheck effects PROGRAM.risp ENTRY --stage 1` for the invocation row of the specialized callback factory fragment and `handlerCheck trace PROGRAM.risp MODULE.rs ENTRY` to predict the sequence of control and host requests for a validated module.

For [recursive groups](../tools/verify/artifact/README.md#trace-general-recursion), [the reader](lean/HandlerGroupRead.lean) checks signatures before bodies and [the solver](lean/HandlerGroupRows.lean) infers rows across call cycles. [The renderer](lean/HandlerGroupRender.lean) proves that numeric function IDs match lexical lookup even when handlers introduce extra functions. [The semantics](lean/HandlerGroupSemantics.lean) relates lexical calls to compiled stack programs under arbitrary outer handlers. `checked_recursive` proves agreement at every depth and on all finite prefixes. The optional `--depth` and `--result` flags control the preview.

For [higher-order recursion](../tools/verify/artifact/README.md#trace-higher-order-recursion), [HandlerGroupCalls](lean/HandlerGroupCalls.lean) follows references from an entry. [HandlerGroupFlow](lean/HandlerGroupFlow.lean) tracks callback identities at each argument, return, capture, operation payload, reply and resumed answer. Two uses of a worker can have distinct rows within one entry. `Solution.invoke_correct` relates packed captures and explicit arguments to the lexical call. `checked_higher_order` connects the recovered module and its linked calls to the byte check.

The reader checks explicit generic instantiations and `Copy` bounds before erasing type arguments in the execution model. The Rust renderer retains type arguments. Multiple clauses share one handler frame. A clause runs outside that frame until the transfer reinstalls it.

[HandlerInputCheck](lean/HandlerInputCheck.lean) proves the optional [termination check](../tools/verify/artifact/README.md#check-a-termination-bound) for fixed arguments and all modeled hosts. It first tries to derive a uniform height by [well-founded descent](lean/HandlerDescent.lean) and [structural inspection](lean/HandlerStringInspect.lean). If needed, [input rank inference](lean/HandlerInputRank.lean) chooses a lexicographic order of string lengths and U32 values, followed by a phase for mutual recursion. [The two-string proof](lean/HandlerLexExample.lean) checks the inferred order and shows why the inner string can reset to an arbitrary new input. [The suffix printer](lean/HandlerInputExample.lean) proves that the automatic checker succeeds even when no single height covers all inputs. [Indirect calls](../spec/verification.md#indirect-string-recursion) check every possible target and account for the captured arguments of lifted lambdas. If no tuple works, [size-change termination](lean/HandlerSCT.lean) follows argument sizes through composed calls. The checker drops edges outside cycles and [removes subsumed generators](../spec/verification.md#subsumption-and-antichains). The [ROBDD search](../spec/verification.md#canonical-reduced-ordered-bdds) represents correlated paths with canonical reduced ordered binary decision diagrams. [Lean proves a linear bound](lean/HandlerSCTCompression.lean) for paired switches where the former cube representation needs exponentially many products. [Dynamic variable reordering](../spec/verification.md#dynamic-variable-reordering) measures candidate layouts on live roots and keeps only smaller diagrams. [Compare two argument orders for the same lamp switches](../tools/verify/artifact/README.md#dynamic-variable-reordering). [Exact ordering](../spec/verification.md#optimal-variable-ordering) minimizes the shared decision count. For connected inputs it tries [peeling tests that need no new nodes](lean/HandlerSCTClosed.lean), [matching](lean/HandlerSCTMatching.lean), [bounds on shared children](lean/HandlerSCTSharing.lean), [adding lower bounds from projected blocks](lean/HandlerSCTBlocks.lean), [cliques of conflicting tests](lean/HandlerSCTDisjoint.lean), [minimum vertex cover for pairwise conjunctions](lean/HandlerSCTCover.lean) and [projection onto fewer tests](lean/HandlerSCTProjectOrder.lean). A [sparse prefix table](lean/HandlerSCTSparse.lean) visits at most `2^n` subsets even for connected diagrams. Each subset [inherits](lean/HandlerSCTInherit.lean) the best order of its shorter prefix when the last test can stay in place. On overflow, the checker [tries a two-test lower bound](lean/HandlerSCTRecovery.lean), then [reconstructs the first incomplete level](lean/HandlerSCTCut.lean) from the smaller solved subsets. If the bounds still differ, a [bounded depth-first pass](lean/HandlerSCTFinish.lean) searches unresolved suffixes with [two-step lookahead](lean/HandlerSCTLookahead.lean) and [cached lower bounds](lean/HandlerSCTSuffix.lean). [The weighted threshold proof](lean/HandlerSCTWeighted.lean) certifies a minimum of 19 decisions across all orders of ten tests. The search skips [interchangeable choices](lean/HandlerSCTExchange.lean). If depth-first search runs out of expansions, a [two-layer search](lean/HandlerSCTBellman.lean) visits at most `2^n−1` subsets and saves only improvements that could still beat the incumbent. [Lean bounds the storage per layer](lean/HandlerSCTBellmanWidth.lean). If a layer overflows, the checker can [search mixed assignments](lean/HandlerSCTAssignments.lean) and [branch on missing decisions](lean/HandlerSCTExtras.lean). For unresolved cases the [exact fallback](lean/HandlerSCTAdaptive.lean) solves [independent groups](lean/HandlerSCTIndependent.lean) separately and streams balanced partitions within each group. Lean proves [polynomial storage bounds](lean/HandlerSCTPolynomial.lean) for the search and reconstruction. [Component detection and work bounds](lean/HandlerSCTFactorBound.lean) give at most `2^n` solver calls and midpoint trials when each group uses at most half the tests. The general bound remains `4^n`. [Lean proves that four is the tight exponential base](lean/HandlerSCTBarrier.lean) for the current exact search on arbitrary shared ROBDDs. The proof uses four nonterminal roots and `2n` decision nodes. A separate [lower bound on reading roots](lean/HandlerSCTProbe.lean) covers any optimizer given an unindexed array. It is linear in the array length on a family with exponentially many roots. [The prefix decision reduction](lean/HandlerSCTOrderOracle.lean) counts the queries needed to recover an optimal order. [The single-root analysis](../spec/single-root-ordering.md) links the [verified selector](lean/HandlerSCTSelectInstance.lean) to the [polynomial-time stack program and lower bound](lean/HandlerSCTSelectGraph.lean). Under deterministic SETH, no fixed base below two works for all polynomial node bounds. Safety checks use exact ordering automatically for up to eight active tests. [Run `handlerCheck optimal`](../tools/verify/artifact/README.md#optimal-variable-ordering) to search without that cutoff. [The preservation proof](lean/HandlerSCTPreservation.lean) checks that the automatic checker still selects the same code. [The swapping example](lean/HandlerSCTExample.lean) proves automatic termination and agreement even though no fixed slot order works. [HandlerWellFounded](lean/HandlerWellFounded.lean) also accepts separate Lean proofs of descent. [String analysis](lean/HandlerStringEval.lean) gives each read a fresh identity and tracks comparisons through calls, closures and resumptions. The [complete decision procedure](../spec/verification.md#deciding-string-equations) handles concatenation, repeated variables and inequalities. [`feasible_iff`](lean/HandlerStringTerms.lean) relates its result to the existence of concrete read values for the whole path. [The agreement theorem](../spec/verification.md#termination-for-every-input) compares concrete replies, resumptions and I/O.

## Checking an I/O translation

From the repository root, these commands validate the exact standalone executable source and inspect the inferred row for the recursive echo function.

```sh
lake build ioCheck ioObserve
cargo build --locked --offline -p risp-interpreter
workdir=$(mktemp -d)
target/debug/risp emit examples/text-io.risp echo > "$workdir/echo.rs"
.lake/build/bin/ioCheck call examples/text-io.risp "$workdir/echo.rs" echo
target/debug/risp effects examples/text-io.risp echo
```

The results are `verified` and `(print next-line)`. To check all functions without a wrapper, emit the source without the entry name and use `ioCheck module SOURCE EMITTED.rs`. The checker parses the original source and recomputes the full Rust file, including the chosen host method, argument order, error locations and return wrapper. Its theorem compares the source and target interaction for every host. Function items, lambdas with owned captures, higher-order parameters and function-valued returns are supported internally. The checker validates the capture order, indirect calls and the host argument and I/O result signatures. A module with capturing lambdas uses `Rc<dyn Fn>` for function values so the returned callback can outlive its creator. The certified grammar and filesystem assumptions are described in the host specification. [Artifact checker](lean/IOArtifact.lean) · [I/O specification](../spec/risp-host-io.md#checked-io-behavior)

The `row` command verifies a proposed bound for every substitution of the function’s row variables. For example, `ioCheck row examples/callback-io.risp send-line '(read-line (row 0))'` checks an open row. The variable refers to the first formal parameter. A claim of just `(read-line)` omits the callback and fails. A closed claim listing all seven operations covers any callback. The following commands check the closed row of the signal-driven caller and its complete standalone wrapper.

```sh
src=examples/callback-io.risp
row=$(target/debug/risp effects "$src" route-on-signal)
.lake/build/bin/ioCheck row "$src" route-on-signal "$row"
target/debug/risp emit "$src" route-on-signal > "$workdir/callback.rs"
.lake/build/bin/ioCheck call "$src" "$workdir/callback.rs" route-on-signal
```

The inferred row is `(print read-line write-file signal-pending)`. The output and file proof applies to every admissible line and signal reply, including host failures that leave a partial write. [Proof for the distributed example](../examples/CallbackIO.lean) · [Checked artifact and row theorem](lean/IORefinement.lean)

For a factory, query the immediate row or the row of a callback in its result. Both commands use zero-based stages. The Rust API exposes the same queries through `Ready::effect_scheme_at(name, stage)`.

```sh
src=examples/factory-io.risp
target/debug/risp effects "$src" acquire             # ((row 0))
target/debug/risp effects "$src" acquire --stage 1   # ((row 0 1))
.lake/build/bin/ioCheck row "$src" acquire --stage 1 '((row 0 1))'
```

The last command verifies the later invocation for every admissible factory. Substituting `'((row 0))'` there fails because it describes the earlier call. [Stage checker theorem](lean/IORefinement.lean) · [Invoking a returned value](lean/IOFactorySound.lean)

You can also replay an invocation against the Lean host. In the following example the input contains `A` and a Windows line ending. The JSON report contains stdout bytes `[65,10]`, the `unit` result, and an empty remaining stdin.

```sh
printf '%s\n' '{"entry":"echo","stdin":[65,13,10]}' > "$workdir/input.json"
.lake/build/bin/ioObserve examples/text-io.risp "$workdir/input.json"
```

A scenario may include `args` (portable Risp value strings), `files` (path to byte array), `signalsEnabled`, zero-based `signals` (request indices), `faults`, and `depth` (maximum nested calls). A fault such as `{"at":0,"kind":"writePrefix","count":3,"message":"disk full"}` commits up to three bytes of a write or file copy before failing. A `mkdirPrefix` fault with `"components":2` leaves up to the first two path components created. The `directories` object supplies initial directory entries, and the report includes the final directory listings and file bytes. The status `cutoff` identifies an incomplete observation and retains the effects seen so far. [Observation tool](lean/IOObserve.lean)

## Compile and validate a script

```sh
workdir=$(mktemp -d)
src=examples/log-filter.risp
target/debug/risp emit-script "$src" > "$workdir/filter.rs"
.lake/build/bin/ioCheck script "$src" "$workdir/filter.rs"
rustc --edition=2024 "$workdir/filter.rs" -o "$workdir/filter"
printf '%s\n' 'INFO start' 'ERROR disk full' | "$workdir/filter"
```

This filter emits `ERROR disk full` on stdout and `1` on stderr. The wrapper reads argv for each invocation and accepts a `Unit` or `U32` main result. In monomorphic I/O functions with owned arguments, direct self calls in the tail position of a block or conditional can reuse the frame. Matching on a datum and mutually recursive calls use the regular call path. [Tail-call proof](lean/IOTailLoop.lean) · [Script validation](lean/IOArtifact.lean) · [Script reference](../spec/scripting.md)

## Remaining compiler proof

General code-generation correctness still needs a target operational semantics for the other emitted Rust constructs and a simulation of their state and control flow. This includes arbitrary ownership moves, mutable loans, polymorphic calls, and unrestricted function-valued arguments. Extending the unary recursive result to heterogeneous signatures requires relating each argument position, passing mode and returned type to its material call frame. General divergence reflection also requires a simulation of every unfinished target evaluation prefix. Extending the result to machine binaries would also require a refinement from the modeled Rust fragment through the actual Rust frontend, backend, runtime ABI and target machine. The all-input theorems use the Lean meanings of the emitted operators and fixed prelude helpers. The executable checks the exact prelude bytes. The Rust standard library and the machine implementation of those operations are part of the native trust boundary. Native observations cover the executions passed to the return validator.
