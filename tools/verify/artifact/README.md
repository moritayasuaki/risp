# Artifact verification

Run `risp tasks check` from the checkout for the complete release check.
Run just these comparisons and their prerequisites with
`risp tasks verify-artifacts`. To inspect a single staged
module, run the following command.

```sh
target/debug/risp tools/verify/artifact/check-staging.risp --file examples/generated-inc.risp
```

The checks use fresh temporary files. They ask the compiler for its current
residuals, certificates, graphs, traces, effect rows and target code. The Lean
checkers run on those outputs. Negative controls change the emitted artifacts
before asking Lean to validate them again.

- `ownership.risp` replays complete traces, strict prefixes and damaged traces.
  It also checks control-flow graphs from the specification and library.
- `typing.risp` compares front-end verdicts and verifies generated core and
  continuation certificates. `machine.risp` checks executions, strict step
  bounds and LF replay heights, including generated datum trees.
- `lf.risp` and `elaborate.risp` erase proofs and build Lean declarations
  independently from the source. `Contracts.lean.in` checks every declaration
  in order, then the module as a whole.
- `staging.risp` follows source byte ranges and helper calls to reconstruct
  residual templates and observations. `generator.risp` translates the source
  generator to Lean, which compares its value to the residual observation.
- `io.risp` verifies emitted Rust and effect rows, compiles native programs
  and checks statuses, standard streams and selected files.

## Handler translation validation

Run from the checkout root after `risp tasks build-rust`. The checker reads
the original Risp program and independently generates the entire expected
Rust file. It compares bytes, including the runtime, capture order, frame
slots, source offsets, deferred actions and optional script wrapper.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-round-trip.risp
target/debug/risp emit "$src" > target/round-trip.rs
"$check" module "$src" target/round-trip.rs
target/debug/risp emit-script "$src" > target/round-trip-script.rs
"$check" script "$src" target/round-trip-script.rs
"$check" effects examples/handler-callbacks.risp logger
"$check" effects examples/handler-callbacks.risp logger --stage 1
```

The first two checks print `verified`. The row queries print `()` for
creating the logger and `(print)` for calling the returned function.

### Inspect resumptions and I/O

`trace` validates a **module** before evaluating the named entry on a
virtual host. Supply stdin with `--input`, a pending signal with `--signal`
and each function argument with a separate `--arg`.
The filesystem starts empty. The command leaves real files untouched.
Use `--state` to include the remaining stdin, both output streams and
written files as byte arrays. The trace reports the same token IDs
exposed by the Rust control hook. The theorem also compares the values
passed to the continuations.

```sh
"$check" trace "$src" target/round-trip.rs main --arg log --input hello
"$check" trace "$src" target/round-trip.rs main --arg log --input hello --partial-write 1 2 --state
```

The first run predicts

```text
Create(0)
Resume(0)
read-line
write-file "log" "got hello"
eprint "saved"
ok
```

The second run fails at host request 1, counting from zero and excluding
control events. The virtual file contains `[103, 111]` (`go`). The deferred
log is skipped. A successful prediction of a program failure prints
`failed` and exits successfully. A validation failure exits nonzero.

### Follow nested requests and recursion

Use the same checker to see where control passes between handlers.

```sh
for src in examples/handler-nested.risp examples/handler-recursive.risp
do
  target/debug/risp emit "$src" > target/handler.rs
  "$check" trace "$src" target/handler.rs main
done
```

In the nested example, an audit frame forwards a logging request to
the middle handler. Its deferred action delegates the same operation
to the outer handler. The inner audit runs before the delegation.
In the recursive example the producer sends `3`, `2`, `1`. Each request
gets a fresh continuation. The base case prints `body` to stdout, then
the pending clauses print `1`, `2`, `3` to stderr. Add
`--partial-write 0 2 --state` to make the base case fail after `bo`.
No deferred message reaches stderr.

For this specialized countdown reader, the count itself proves descent.
`trace` follows the countdown to completion. Module and script validation
compare the emitted loop without executing it. Large counts can exhaust
resources when pending actions accumulate.

### Trace general recursion

[The tree example](../../../examples/handler-tree.risp) installs a handler
at each branch, makes two recursive calls and adds the results.

```sh
src=examples/handler-tree.risp
target/debug/risp emit "$src" > target/tree.rs
"$check" trace "$src" target/tree.rs tree --arg 2 --result
"$check" trace "$src" target/tree.rs main --depth 3
"$check" trace "$src" target/tree.rs main --depth 4
```

The first trace shows three fresh tokens, prints `1`, `1`, `2` to stderr and
returns `4`. Starting at `main` costs one more call. Depth 3 ends in
`cutoff` after two resumptions. Depth 4 reaches both subtrees and prints
`4`. Each sibling gets the same remaining depth.

[The mutual example](../../../examples/handler-mutual.risp) alternates
between `ping` and `pong`. Both can request the logger installed in `main`.
The first line of input chooses the base case.

```sh
src=examples/handler-mutual.risp
target/debug/risp emit "$src" > target/mutual.rs
"$check" effects "$src" main
input=$(printf 'write\nhello')
"$check" trace "$src" target/mutual.rs main --arg log --input "$input" --state
"$check" trace "$src" target/mutual.rs main --arg log --input "$input" --partial-write 2 2 --state
```

The row is `(print eprint read-line write-file)`. The successful write
stores `hello` and the deferred logger emits `pong`, `ping`, `pong`, `ping`.
The failed write leaves just `he` in the virtual file and skips all four logs.

For general groups, `trace` first tries to establish termination for all
host replies. Supply `--depth N` to skip that analysis and inspect a finite
prefix, including for code that may loop. It counts active calls including
the entry. A cutoff means the preview stopped before the next call.
There is no default depth or fixed maximum. Branching recursion can still
require exponential work.

### Trace higher-order recursion

In [handler-higher.risp](../../../examples/handler-higher.risp), `walk`
calls a function value at every step. `main` passes `(fn-val note)`.
Each call to `note` performs `Visit.step` and resumes with Unit.

```sh
check=.lake/build/bin/handlerCheck
src=examples/handler-higher.risp
target/debug/risp emit "$src" > target/higher.rs
"$check" module "$src" target/higher.rs
"$check" effects "$src" main
"$check" trace "$src" target/higher.rs main
```

The inferred row is `(print eprint)`. The first three pairs of events are
`Create(0)`, `Resume(0)` through `Create(2)`, `Resume(2)`. The base case
prints `done`. The clauses then print `1`, `2`, `3` to stderr.

In [handler-higher-mutual.risp](../../../examples/handler-higher-mutual.risp),
`send` and `receive` forward a closure that owns a path. Its argument is
read only at the base case. The closure sends one more request to the
outer handler and writes the text to the captured path.

```sh
src=examples/handler-higher-mutual.risp
target/debug/risp emit "$src" > target/relay.rs
"$check" effects "$src" main
"$check" trace "$src" target/relay.rs main --arg log --input hello --state
"$check" trace "$src" target/relay.rs main --arg log --input hello --partial-write 1 2 --state
```

The successful run logs `save`, `send`, `receive`, `send` after writing
`hello`. The failed write leaves `he` in the virtual file and stderr empty.
Try `--depth 5` to stop after the input request, before the callback enters.
An indirect invocation consumes one level, just like a direct call.

### Check a termination bound

Use `terminates` with a recursive group, an entry and its arguments.
It checks the exact module bytes first. Omit `--depth` to derive a proof
by well-founded descent. [The copier](../../../examples/handler-descent.risp)
reads one arbitrary line per step, resumes the handler and prints that line.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-descent.risp
target/debug/risp emit "$src" > target/descent.rs
"$check" terminates "$src" target/descent.rs copy --arg 300
"$check" trace "$src" target/descent.rs copy --arg 2 --input "$(printf 'one\ntwo')"
```

The first check prints `verified` without any sample input. The trace
creates and resumes two distinct tokens, prints `one` and `two`, then
logs `1` and `2` as the handlers return. The proof covers early errors too.

[The checker](../../../compiler/lean/HandlerDescent.lean) tracks each
function on the active path. Revisiting it requires progress, such as
a smaller counter, a shrinking callback chain or a one-time change of
phase. Siblings start from the same parent. The checker inspects all
feasible branches by structural recursion and derives the call height.
If this does not yield a height, the checker tries to infer an
[input-dependent relation](#input-dependent-recursion). When both
checks fail, termination remains unknown.

Use `terminates --depth N` to check a specific proposed height independently.
For example, the same worker delivers a String and a U32 under one handler.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-generic.risp
target/debug/risp emit "$src" > target/generic.rs
"$check" terminates "$src" target/generic.rs main --depth 5
"$check" trace "$src" target/generic.rs main --depth 4
```

The first command after emission prints `verified`. With one fewer call
level the trace ends in `cutoff`. The certificate covers every modeled
host and control observer for the supplied arguments, including both
values of each signal test. A host error can end the run early.
Internal guard failures, escaping operations and cutoffs prevent this
fixed-height certificate.

#### Input-dependent recursion

[The suffix printer](../../../examples/handler-line-tail.risp) asks for one
line, then handles one operation per Unicode scalar. No single depth works
for every line. Omit `--depth` to infer the decreasing argument.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-line-tail.risp
target/debug/risp emit "$src" > target/line-tail.rs
"$check" terminates "$src" target/line-tail.rs main
"$check" trace "$src" target/line-tail.rs main --input '猫🌍'
```

The first check prints `verified`. The trace prints `猫🌍`, resumes token 0,
prints `🌍`, resumes token 1, then logs `🌍` and `猫🌍` to stderr. An empty
line needs no resumption. Try `terminates` with `--depth 64` to see a
proposed uniform bound rejected.

The checker recognizes `(string-equal s "")` in either operand order.
In the nonempty branch, `(string-tail s)` has strictly fewer Unicode
scalars. You can pass the tail directly or bind it to a local with
`let`. Removing the test permits an empty string to call itself forever.
A fresh read is also insufficient evidence of a decrease.

[The file example](../../../examples/handler-file-tail.risp) passes
a tag and the remaining text between `ping` and `pong`. The checker
selects the second parameter. Only `ping` shortens it. `pong` forwards it
to `ping`, so every round trip makes progress.

```sh
src=examples/handler-file-tail.risp
target/debug/risp emit "$src" > target/file-tail.rs
"$check" terminates "$src" target/file-tail.rs main --arg note
"$check" trace "$src" target/file-tail.rs main --arg note --input '🌍a' --state
```

This trace writes only to the virtual file `note`. The proof allows the
file read to return *any* string and covers early host failures. Each
individual run has a finite witness. [Lean proves](../../../spec/verification.md#input-dependent-recursion)
the same completed report for the interpreter and the linked program,
including all token IDs, I/O and final state. Large inputs can still
exhaust time, stack or memory. Printing every suffix takes quadratic
output space.

#### Shortening a string through a callback

[The indirect example](../../../examples/handler-indirect-tail.risp)
passes `(fn-val again)` to `walk`. Only the callback invocation shortens
the line. The callback forwards the suffix unchanged to the next worker.

```risp
(def walk () ((s String) (f (Fn (String) Unit))) Unit
  (if (string-equal s "") (unit)
    (begin
      (perform Tick.step (string-concat s ""))
      (invoke f (string-tail s)))))

(def again () ((s String)) Unit
  (walk s (fn-val again)))
```

```sh
lake build handlerCheck HandlerIndirectExample
check=.lake/build/bin/handlerCheck
src=examples/handler-indirect-tail.risp
target/debug/risp emit "$src" > target/indirect-tail.rs
"$check" terminates "$src" target/indirect-tail.rs main
"$check" trace "$src" target/indirect-tail.rs main --input 'a猫'
```

The checker prints `verified` without receiving an input line. The trace
prints `a猫` and `猫`, resuming tokens 0 and 1 in order. It logs `猫` and
`a猫` on the way back. Append `--depth 5` to the trace to stop after the
second resumption. Depth 6 suffices for this line. [Lean proves](../../../compiler/lean/HandlerIndirectExample.lean)
that no depth suffices for every line.

[The closure example](../../../examples/handler-closure-tail.risp) passes
a shorter string to a lambda that captures a path. The checker follows
the string from the first worker parameter to the second slot of the
lifted lambda. The captured path occupies the first slot.

```sh
src=examples/handler-closure-tail.risp
target/debug/risp emit "$src" > target/closure-tail.rs
"$check" terminates "$src" target/closure-tail.rs main --arg note
"$check" trace "$src" target/closure-tail.rs main --arg note --input 'a猫' --state
```

The virtual file `note` contains `a猫`. The deferred logs are `note: 猫`
and `note: a猫`. Running the source directly replaces the named file.

When several callback targets are possible, every target must pass.
For example, choosing between a named function and a closure with
`signal-pending` checks both. Passing a shorter string to a callback
that ignores it and recurses on the original captured text fails the
check. [Proof details](../../../spec/verification.md#indirect-string-recursion)

#### Lexicographic recursion

[The two-string worker](../../../examples/handler-lex.risp) takes a
callback and two strings, `x` and `y`. It invokes the callback in two ways.

| Condition | Call | First decrease |
| --- | --- | --- |
| `y` has text | `(invoke f x (string-tail y))` | Length of `y` |
| `y` is empty and `x` has text | `(invoke f (string-tail x) (read-line))` | Length of `x` |

Both empty strings end the recursion. Lean infers the order
`(length x, length y, phase)`. The fresh line can be arbitrarily long
because the first coordinate already decreased. The callback `again`
forwards both strings to `walk` and lowers the phase.

```sh
lake build handlerCheck HandlerLexExample
check=.lake/build/bin/handlerCheck
src=examples/handler-lex.risp
target/debug/risp emit "$src" > target/lex.rs
"$check" terminates "$src" target/lex.rs main
"$check" trace "$src" target/lex.rs main --input "$(printf 'x\ny\n猫z')"

src=examples/handler-lex-closure.risp
target/debug/risp emit "$src" > target/lex-closure.rs
"$check" terminates "$src" target/lex-closure.rs main --arg note
"$check" trace "$src" target/lex-closure.rs main --arg note --input "$(printf 'ab\n行')" --state
```

Both checks print `verified` without a depth or any sample input.
The first trace prints `y`, `x`, `猫z`, `z` and resumes tokens 0 through 3.
It logs those strings in reverse order as the handlers return.

[The second worker](../../../examples/handler-lex-closure.risp) saves a
path in a closure and passes columns before rows to that closure. Lean
tracks rows first in both functions. The trace writes `ab` to the virtual
file `note`, reloads it after shortening the row string, then prints
`/ab` and `/b`. Running this source directly replaces the named file.

The checker also recognizes a U32 countdown using `(add n 4294967295)`
in the nonzero branch of `(is-zero n)`. A tuple can mix U32 values and
string lengths. An unguarded decrement can wrap around, and an arbitrary
read cannot replace an earlier coordinate when only a later one shrinks.
[Read the proofs and limits](../../../spec/verification.md#lexicographic-recursion).

#### Size-change termination

[The swapping worker](../../../examples/handler-sct.risp) stops when
the first string is empty. Otherwise it prints that string through a
handler and invokes a callback to start the next iteration.

```risp
(invoke f y (string-tail x))
```

The callback `again` passes both arguments back to `walk`. Either
argument position can grow on a single trip. Follow the strings through
two trips instead.

| Trip | First argument | Second argument |
| --- | --- | --- |
| Start | `x` | `y` |
| One | `y` | `tail x` |
| Two, if reached | `tail x` | `tail y` |

Each call checks for empty text first. Both strings are strictly
shorter if the second trip completes. Lean finds this pattern
automatically, even though no fixed argument order works.

```sh
lake build handlerCheck HandlerSCTExample
check=.lake/build/bin/handlerCheck
src=examples/handler-sct.risp
target/debug/risp emit "$src" > target/sct.rs
"$check" terminates "$src" target/sct.rs main
"$check" trace "$src" target/sct.rs main --input "$(printf 'ab\n猫')"

src=examples/handler-sct-closure.risp
target/debug/risp emit "$src" > target/sct-closure.rs
"$check" terminates "$src" target/sct-closure.rs main --arg note
"$check" trace "$src" target/sct-closure.rs main --arg note --input "$(printf '猫\nab\nz')" --state
```

Both checks print `verified` before seeing any input. The first trace
prints `ab`, `猫`, `b`, resuming tokens 0 through 2 in that order. It
logs `b`, `猫`, `ab` to stderr as the handlers return.

[The closure](../../../examples/handler-sct-closure.risp) captures a
path. The worker reloads the file after each swap, so its third string
can restart at any length. The trace writes `猫` to the virtual file
`note`, reads it three times and prints `z/猫`, `b/猫`, `/猫`. Running
the source directly overwrites the supplied path.

An unguarded `string-tail` can preserve size on empty text. It can
connect two steps in the proof, but a cycle must still guarantee a
strict decrease. Choosing between callbacks checks every possible
sequence of targets. [See the criterion and proof](../../../spec/verification.md#size-change-termination).

#### Checking size-change optimizations

Run [the comparison tests](HandlerSCTTests.lean) against full saturation,
the frontier search, antichains, cubes and ROBDDs with fixed, dynamic
and exact ordering.

```sh
lake build handlerCheck HandlerSCTExample HandlerSCTFamily HandlerSCTSymbolicFamily HandlerSCTCompression HandlerSCTInterleaved HandlerSCTPreservation \
  HandlerSCTWeighted HandlerSCTBarrier HandlerSCTProbe HandlerSCTOrderOracle HandlerSCTSingleCompose \
  HandlerSCTSingleBound HandlerSCTSelectGraph HandlerSCTSelectWork
lake env lean tools/verify/artifact/HandlerSCTTests.lean
```

The tests check all 625 ordered pairs of two-slot self-graphs with
unknown, weak or strict origins. They compare 625 products of arc choices
with explicit expansion and check that correlated choices stay together.
The Boolean tests compare both Apply operations with direct construction
on all 256 ordered pairs of two-variable truth tables.
The three concrete searches also count compatible path extensions on
larger examples, including the last reference round.

| Example | All pairs | Frontier | Antichain |
| --- | ---: | ---: | ---: |
| 20 edges leading into a two-function cycle | 5,504 | 5 | 4 |
| Callback cycle with a capture | 126 | 13 | 8 |
| Five copies of the same callback cycle | 470 | 13 | 8 |
| Two independent cycles | 172 | 18 | 11 |
| Alternating branches that lose the decreasing value | 360 | 22 | 22 |
| Failing graph in the initial set | 176 | 0 | 0 |

The counts exclude the separate idempotence test. All three columns
count concrete compositions. A symbolic operation can cover many of them.
[Lean proves the work bound and preservation of behavior](../../../spec/verification.md#avoiding-redundant-graph-compositions).

#### Antichains and signals

[The callback example](../../../examples/handler-antichain.risp) rotates
two input strings and four labels. Each trip shortens one string.
When a signal is pending, the callback keeps the outgoing label.
Otherwise it replaces that label with `"*"`. The second call gives
weaker guarantees about the labels, but the same decrease in the
strings. Its graph covers both possibilities for termination checking.

```sh
check=.lake/build/bin/handlerCheck
src=examples/handler-antichain.risp
target/debug/risp emit "$src" > target/antichain.rs
"$check" terminates "$src" target/antichain.rs main
"$check" trace "$src" target/antichain.rs main --input "$(printf 'abc\nxy')"
"$check" trace "$src" target/antichain.rs main --input "$(printf 'abc\nxy')" --signal
```

The first trace ends its stdout output with `c/*`. With `--signal`,
the first poll consumes the pending signal and preserves the label
`a`, so the last line is `c/a`. Both traces resume tokens 0 through 4
and log the labels to stderr in reverse order. The signal still affects
execution even though the termination analysis can share one graph.

The [tests](HandlerSCTTests.lean) compare retained graph counts and
attempted extensions for the previous frontier and the antichain.

| Input | Graphs before | Graphs after | Extensions before | Extensions after |
| --- | ---: | ---: | ---: | ---: |
| Parsed callback above | 257 | 13 | 386 | 21 |
| Eight optional decreases | 255 | 8 | 2,040 | 64 |
| Seven optional decreases and a weaker initial graph | 128 | 1 | 1,024 | 1 |
| Weaker graph discovered during composition | 130 | 1 | 1,170 | 18 |

Reversing the last input raises the optimized count to 81 extensions
while retaining the same single graph. These counts measure work in the search. [Lean proves the general result](../../../spec/verification.md#subsumption-and-antichains),
including a family with at least `2^n` graphs reduced to one. Other
families can still have exponentially many incomparable graphs.

#### Symbolic callbacks

[Run this worker](../../../examples/handler-symbolic.risp) with two input
strings and a command for each turn. It rotates the strings through an
indirect call and shortens the first string. Four flags record a pending
signal and the commands `a`, `b` and `c`. A signal takes priority over
the command on that turn.

```sh
check=.lake/build/bin/handlerCheck
src=examples/handler-symbolic.risp
target/debug/risp emit "$src" > target/symbolic.rs
"$check" terminates "$src" target/symbolic.rs main
input="$(printf 'abc\nxy\na\nb\nc\n-\n-')"
"$check" trace "$src" target/symbolic.rs main --input "$input"
"$check" trace "$src" target/symbolic.rs main --input "$input" --signal
```

| Execution | First two lines on stdout | Last line on stdout |
| --- | --- | --- |
| Normal | `abc/0000`, `xy/0100` | `c/0111` |
| With `--signal` | `abc/0000`, `xy/1000` | `c/1011` |

Both runs resume tokens 0 through 4. The handler writes each label to
stderr after resuming, so the labels reappear in reverse order.

The parsed example produces 149 concrete cyclic paths. Subsumption alone
leaves 128 incomparable graphs. The [cube checker](../../../spec/verification.md#symbolic-size-change-graphs)
stores 25 groups of choices. The ROBDD has 84 decision nodes. The [tests](HandlerSCTTests.lean) expand the
small result to check every path against both concrete baselines.

A [separate family](../../../compiler/lean/HandlerSCTSymbolicFamily.lean)
isolates the independent flags. The tests check that the cube solver
returns one cube for 0, 1, 2, 8, 32 and 128 flags. At 128 flags the cube
has 258 arc choices across 130 slots and denotes `2^128` incomparable
graphs. These are representation counts. The input generators, temporary
products and coverage checks also take space. Highly correlated choices
can still require exponential work.

#### Correlated callbacks

In [handler-correlated.risp](../../../examples/handler-correlated.risp)
each switch lights **both** lamps in a pair. Four switches control the
alarm and the commands `a`, `b` and `c`. On each trip the worker reads a
command and invokes a callback. A pending signal overrides that command.

```sh
check=.lake/build/bin/handlerCheck
src=examples/handler-correlated.risp
target/debug/risp emit "$src" > target/correlated.rs
"$check" terminates "$src" target/correlated.rs main
input="$(printf 'abc\nxy\na\nb\nc\n-\n-')"
"$check" trace "$src" target/correlated.rs main --input "$input"
"$check" trace "$src" target/correlated.rs main --input "$input" --signal
```

| Execution | Second line on stdout | Last line on stdout |
| --- | --- | --- |
| Normal | `xy/00-11-00-00` | `c/00-11-11-11` |
| With `--signal` | `xy/11-00-00-00` | `c/11-00-11-11` |

Both traces resume tokens 0 through 4 and write the labels to stderr
in reverse order. The [tests](HandlerSCTTests.lean) query the actual
inferred graph set to check that splitting the alarm pair is impossible.

The four-switch program produces 149 cyclic paths. Its four ROBDD roots
share 143 decision nodes. A separate [paired-switch family](../../../compiler/lean/HandlerSCTCorrelated.lean)
isolates the effect of correlation. Each of its `n` pairs either keeps
both old values or copies the source to both slots. Combining two masks
in one cube would permit a split pair.

| Pairs in the isolated family | Minimum cubes | Maximum ROBDD decision nodes |
| ---: | ---: | ---: |
| 4 | 16 | 26 |
| 8 | 256 | 50 |
| 16 | 65,536 | 98 |
| 64 | 2⁶⁴ | 386 |
| 128 | 2¹²⁸ | 770 |

[Lean proves these bounds for every pair count](../../../compiler/lean/HandlerSCTCompression.lean).
The counts refer to two different units of representation. One cube
contains a list of choices per slot. One decision node has a variable
and two branches. The bound excludes the two terminals and temporary
construction tables. [See the algorithm, proof and limits](../../../spec/verification.md#canonical-reduced-ordered-bdds).

#### Dynamic variable reordering

[handler-reordered.risp](../../../examples/handler-reordered.risp) takes
the four left lamps first, followed by the four right lamps. Each switch
still changes a pair. Compare the traces with the [adjacent-pair version](#correlated-callbacks).

```sh
check=.lake/build/bin/handlerCheck
src=examples/handler-reordered.risp
target/debug/risp emit "$src" > target/reordered.rs
"$check" terminates "$src" target/reordered.rs main
input="$(printf 'abc\nxy\na\nb\nc\n-\n-')"
"$check" trace "$src" target/reordered.rs main --input "$input"
"$check" trace "$src" target/reordered.rs main --input "$input" --signal
```

Both programs print `c/00-11-11-11` last under normal input and
`c/11-00-11-11` with the signal. Tokens 0 through 4 resume once each.
The checker can change the order of decisions without changing the
callback's arguments, the order of effects or the lamp pairing.

| Parsed program | Cyclic paths | Fixed-order nodes | Dynamic nodes |
| --- | ---: | ---: | ---: |
| Adjacent lamps | 149 | 143 | 143 |
| Separate banks | 149 | 666 | 143 |

The [tests](HandlerSCTTests.lean) check those node counts, compare path
membership with explicit closure and reject a graph where just one alarm
lamp changes. They also move a root across an arity boundary and check
that a missing origin cannot become a valid reference.

A [separate graph family](../../../compiler/lean/HandlerSCTSeparated.lean)
isolates this ordering effect. With seven separated pairs, the fixed
solver returned 6,560 decisions and the dynamic solver returned 44.
For 64 pairs, the tests check that the dynamic solver selects interleaving
and returns at most 386 decisions. They skip the exponential baseline at
that size. [Lean proves the bounds and explains their scope](../../../spec/verification.md#dynamic-variable-reordering).

#### Optimal variable ordering

To find a smallest shared ROBDD for the swapping callback, run the
uncapped size-change checker on the emitted module.

```sh
lake build handlerCheck
src=examples/handler-sct.risp
target/debug/risp emit "$src" > target/optimal-sct.rs
.lake/build/bin/handlerCheck optimal "$src" target/optimal-sct.rs main
```

```text
variables 8
nodes 27 -> 9
roots 4 largest-component 8
sparse complete subsets 256 repairs 189
balanced work 0 peak-roots 0
order [0:weak(0), 1:weak(1), 2:none, 0:weak(1), 0:strict(1), 1:strict(0), 0:strict(0), 1:strict(1)]
verified
```

The order lists individual tests in evaluation order. For example,
`1:strict(0)` asks whether callee argument 1 can be strictly smaller
than caller argument 0. A weak arc allows equality. `2:none` tests for
an unknown origin. Argument indices start at zero.

The final closure had 27 distinct decisions after dynamic ordering.
Nine suffice across all roots in the best order. The final search reports
four distinct input roots, including the default false terminal.

The sparse pass visited 256 subsets and stored 189 orders within a
budget of `8 × (27 + 1) = 224` entries. The other subsets inherit an
order. For instance, if the table saves `[y,x]` for `[x,y]`, it can
produce `[y,x,z]` for `[x,y,z]` without another entry. Each subset
can require several prefix evaluations. Compare `subsets` and `work`
separately.

- `sparse complete` means the prefix table sufficed.
- `sparse recovered` means a lower bound or another bounded search
  certified the optimum after the table filled.
- `cut-visits` counts additional subsets visited at the first incomplete
  level. The checker reconstructs a cheapest prefix from smaller subsets
  and tries each possible next test. If the bounds still differ,
  `replay` counts subsets revisited at that level and `expanded` counts
  depth-first expansions across all suffixes.
- `rolling subsets` counts nonempty subsets processed with two adjacent
  layers when the depth-first search runs out of expansions.
  `peak-layer-key-refs` counts tests in the keys of the largest layer.
  An entry for six tests costs six key references and six more in the
  saved order. If a layer overflows, the checker discards its answer.
- `sparse overflow` means the bounded passes were inconclusive. The
  unrestricted balanced search then computed the optimum.
- `sparse skipped` means the support split into independent groups,
  the original order was already tight, or an earlier check succeeded.
- `structural certificate verified` means the order met a lower bound
  before subset enumeration. The checker can use the roots alone,
  forced children, projected blocks or cliques of conflicting tests. `cover subsets` counts subsets examined by the
  vertex cover solver for positive two-test conjunctions.
- `assignment leaf budget` appears when the rolling table overflowed
  and the checker tried different assignments to the other
  tests for each pair. This conservative upper bound allows every
  assignment even if a pair already has a witness.
- `missing-decision visits` counts forests explored when the checker
  tries adding forced decisions to the roots. It visits at most `2^n`
  forests. A zero count is omitted.
- `projection work` counts calls and midpoint trials on a smaller
  diagram obtained by fixing some tests. Its `peak-roots` measures
  simultaneous root references for that search.
- `balanced work` counts recursive calls and completed midpoint trials
  of the unrestricted solver. Its `peak-roots` counts root references
  held by simultaneous search frames. Both counters exclude the
  projection, sparse storage, component detection, temporary splits
  and translation maps.

`largest-component` counts the most tests that must be considered
together. Two tests are connected if they occur in a common root, or
through a chain of such roots. All eight tests above are connected.
To see a split into five and three tests, run the same commands with
`src=examples/handler-closure-tail.risp`. The result includes

```text
variables 8
nodes 11 -> 8
roots 5 largest-component 5
sparse skipped subsets 0 repairs 0
balanced work 33 peak-roots 27
```

The previous whole-table search took 1,017 work units and retained up to
43 root references for that same minimum. With eight tests, a largest
component of four guarantees at most 256 work units. Five guarantees at
most 1,024. See the [Lean bounds](../../../spec/verification.md#optimal-variable-ordering)
for the precise cost model and the general `4^n` worst-case upper bound.

The balanced solver streams candidate partitions of the
tests into two equal or nearly equal groups. When one half fills, the
remaining tests must all go to the other half. For eight tests this
reduces the top-level iterator from 325 calls to 139 while visiting the
same 70 splits. The `work` counter counts these 70 trials and records
the recursive searches separately from iterator overhead.

The checker solves the first half before the second. Each order of the first half leaves the same remaining
problem, though some prefixes cost more than others. The checker can
recompute that problem when needed and release results between trials.

[The regression tests](HandlerSCTTests.lean) rebuild all 24 orders of a
four-variable, two-root table and compare three-variable truth tables
with exhaustive search. On eight-variable parity, all orders tie at
15 nodes. The previous dynamic program cached 247 subsets. The balanced
solver took 12,811 calls and trials and retained at most 13 root references
across its search frames. A 64-test conjunction takes one solver call
because the existing order already meets the lower bound. With 64 independent
XOR pairs the solver orders 128 tests in 448 work units. A regression
adds a bridging root between two groups to check that the solver keeps
all connected tests together. The overflow tests include a 32-test
input with a zero-entry budget that stops at subset 34. With the normal
budget, the tests also exercise prefix recovery in isolation. For
`looseCalls`, the two-test bound is eleven and another 126 visits
at level four certify twelve. For `smallGap`, the lower bound is
thirteen and the best trial costs fourteen. After removing equivalent choices,
two-step lookahead proves fourteen optimal with 31 price checks and
zero further expansions.

The normal search solves `smallGap` earlier. Fixing four common tests
to true leaves five tests whose optimum is ten. Restoring the four
tests costs one node each. The resulting fourteen nodes attain the
lower bound. The counters for this nine-test case are

```text
sparse skipped subsets 0 repairs 0
projection work 223 peak-roots 37
balanced work 0 peak-roots 0
```

With twenty common tests the same projected search proves a minimum
of thirty. On a 64-test path of pairwise conjunctions, matching proves
a minimum of 95 without visiting subsets.

On the eleven-test ring, each root is the disjunction of three
consecutive tests. The structural certificate proves 23 decisions.
They consist of eleven roots, eight distinct children and four
grandchildren. Independently, two-step lookahead lets the prefix
search finish in 462 price checks without expanding a suffix. The regression
compares both routes with the full dynamic program.

The twelve-test example joins three disjoint majorities of three
tests and three individual tests with OR. Setting all other tests
to false exposes a majority. Each majority needs four decisions even
when an order interleaves the groups. The checker certifies the minimum
of `3 × 4 + 3 = 15` before visiting any subset. The same proof handles
21 majorities plus three individual tests, with 87 decisions.
With an unrelated singleton root, the original twelve-test component
still gets its own certificate. Only the singleton uses a balanced
solver call, and the forest costs 16.

A projection can use different values for the other tests. For three
XOR pairs joined by OR with `¬x6 ∨ x7 ∨ x8`, the checker sets the last
three tests to true, false and false. The block check certifies twelve
decisions. The separate exhaustive assignment test agrees.

For the weighted threshold `x₁ + 2x₂ + … + 10x₁₀ ≥ 9`, the checker
reduces 24 decisions to 19. It looks two tests ahead and saves lower
bounds for the remaining tests when a branch completes. The solver
uses 104 expansions, saves 101 bounds and needs no unrestricted calls.
The [Lean proof](../../../compiler/lean/HandlerSCTWeighted.lean) covers
all permutations, including orders with a heavy test first.

Run the optimizer on this example from the repository root.

```sh
lake build HandlerSCTWeighted
lake env lean --stdin <<'LEAN'
import HandlerSCTWeighted
open Risp.HandlerGroup.SizeChange.ROBDD.Exact
#eval
  let a := Adaptive.solve Weighted.forest Weighted.tests
  (a.cost, a.order.map (fun v => v.1+1), a.stats.expanded, a.work)
LEAN
```

The result lists the minimum, one-based test order, expansions and
unrestricted work.

```text
(19, [4, 5, 3, 1, 2, 6, 7, 8, 9, 10], 104, 0)
```

For the larger threshold `x₁ + 2x₂ + … + 12x₁₂ ≥ 12`, the depth-first
search exhausts its budget. The [two-layer search](../../../compiler/lean/HandlerSCTBellman.lean)
then certifies 35 decisions with 4,095 subset visits and a peak of
4,350 key references per layer. The same family with 13 tests and
threshold 13 still needs unrestricted search. Its peak of 8,784 leaves
room for four more references, but the next key needs six.

Before unrestricted search, the counters total at most `10 × 2^n` units
plus at most `n(n−1) × 2^n` assignment leaves. Each unit can take
polynomial time. The general upper bound remains `4^n` calls and trials.

**Reproduce the worst-case family**

A small disconnected table illustrates why a larger rolling table
alone cannot solve the general problem. Its last test is independent.
The other tests share two conjunctions with opposite signs. A third
root singles out the first test. The solver skips both subset passes
and the component needs balanced search.

```sh
lake build HandlerSCTBarrier
lake env lean --stdin <<'LEAN'
import HandlerSCTBarrier
open Risp.HandlerGroup.SizeChange.ROBDD.Exact
#eval
  let t := Barrier.family 8
  let a := search t
  ((variables t).length, t.nodeCount, a.cost, a.stats.rolling, a.work)
LEAN
```

The result `(9, 18, 17, 0, 12504)` gives the total test count, input and
optimal node counts, rolling visits and balanced work. The [regression
test](HandlerSCTTests.lean) also checks the rebuilt table and compares
the minimum with full dynamic programming.

| Tests | Input nodes | Optimal nodes | Balanced calls and split trials |
| ---: | ---: | ---: | ---: |
| 9 | 18 | 17 | 12,504 |
| 10 | 20 | 19 | 53,747 |
| 11 | 22 | 21 | 176,177 |
| 12 | 24 | 23 | 669,251 |
| 13 | 26 | 25 | 2,063,357 |
| 14 | 28 | 27 | 8,836,137 |

[Lean proves the asymptotic limit](../../../compiler/lean/HandlerSCTBarrier.lean)
of this optimizer on arbitrary shared ROBDDs. For any fixed rational
base below four, some members exceed that base raised to the number
of tests times any fixed polynomial. The [proof guide](../../../spec/verification.md#optimal-variable-ordering)
explains the scope of this result.

**Reproduce the root-array lower bound**

The five-test example changes just one of six roots. Both replacements
use the same eight decision nodes and have optimum seven. An order
solving one costs eight on the other.

```sh
lake build HandlerSCTProbe HandlerSCTOrderOracle
lake env lean --stdin <<'LEAN'
import HandlerSCTProbe
open Risp.HandlerGroup.SizeChange.ROBDD.Exact
#eval
  let ds := Probe.base 0
  let xs := Probe.variables 0
  let a := Probe.change 0 0 false
  let b := Probe.change 0 0 true
  let p := Space.solve a xs
  let q := Space.solve b xs
  (xs.length,ds.length,count ds,p.cost,q.cost,problem.cost a q.order,problem.cost b p.order)
LEAN
```

Expected output is `(5, 6, 8, 7, 7, 8, 8)`. The [regression test](HandlerSCTTests.lean)
also compares the node sets and checks prefix-budget recovery using
all six permutations of the three fixed tests.

[The reader proof](../../../compiler/lean/HandlerSCTProbe.lean) covers
arbitrary adaptive strategies on unindexed root arrays. At `n = k+5`
tests it forces `4^k` reads for an exact order or `4^k/3` in expectation
with per-input error at most one third and finite uniform randomness.
The array itself has `2·4^k+4` entries. [The proof guide](../../../spec/verification.md#optimal-variable-ordering)
explains why this leaves the running time with polynomial input-size
factors unresolved. [The decision reduction](../../../compiler/lean/HandlerSCTOrderOracle.lean)
counts queries and verifies witnesses. It does not change the runtime optimizer.

**Single-root lower bounds**

```sh
lake build HandlerSCT HandlerSCTWeighted HandlerSCTBarrier HandlerSCTProbe HandlerSCTOrderOracle \
  HandlerSCTSingleCompose HandlerSCTSingleBound HandlerSCTSelectGraph HandlerSCTSelectWork \
  HandlerGroupRead HandlerSCTSymbolicFamily HandlerSCTCompression HandlerSCTInterleaved
lake env lean tools/verify/artifact/HandlerSCTTests.lean
```

[The argument and its hypotheses](../../../spec/single-root-ordering.md)
cover one compact root. The tests check clause costs against the reduced
diagrams, try all 120 interleavings of a tagged example and check the
MaxCut graph built for a formula containing an empty clause. They also
check all 32 inputs to a small selector, a round trip through the shared
DAG format, the marking step and a generated tag bank. The asymptotic
proof establishes compactness and recovers SAT from every optimum.
[The stack program](../../../compiler/lean/HandlerSCTSelectGraph.lean)
constructs the graph in polynomial time. The tests check that
`Selector.graphTime` has no premises and that `Selector.compact_order`
requires only deterministic SETH and the choice of rate. The production
optimizer is unchanged.

Ordinary `terminates` and `trace` runs try uniform and lexicographic
proofs first. Inside size-change analysis, each safety check uses exact
search for up to eight active tests and dynamic ordering above that.
`optimal` requires a validated recursive entry and a size-change proof.
It takes no sample arguments and runs exact search at every sweep.
Ordering uses polynomial space in the input forest size. Its running
time can still grow exponentially, so start with a small example.
[Lean proves the minimum and agreement for every input](../../../spec/verification.md#optimal-variable-ordering).

#### Arbitrary lines and files

[handler-inputs.risp](../../../examples/handler-inputs.risp) reads a greeting
from a file and allows up to three attempts to enter a name. The checker
can certify this without a file on disk or an example name.

```sh
src=examples/handler-inputs.risp
target/debug/risp emit "$src" > target/inputs.rs
"$check" terminates "$src" target/inputs.rs main --arg greeting --depth 4
```

Depth 4 covers the longest path through the retries. Depth 3 leaves a
possible cutoff. Each `read-file` and `read-line` may return any String,
independently of all earlier reads. The proof also covers failures such
as a missing file or end of input. It assumes each host request returns
a reply or error. Waiting for a person to type has no time bound.

[handler-file-input.risp](../../../examples/handler-file-input.risp)
lets you inspect an entire write and read on the virtual host.

```sh
src=examples/handler-file-input.risp
target/debug/risp emit "$src" > target/file-input.rs
"$check" terminates "$src" target/file-input.rs main --arg note --depth 2
"$check" trace "$src" target/file-input.rs main --arg note --input '🌍' --state
```

The trace shows two resumptions and four bytes in the virtual file.
Add `--partial-write 1 2` to see the failed write leave two bytes
and skip both resumptions. Only `--arg` and `--depth` apply to `terminates`.

#### String comparisons

[handler-guards.risp](../../../examples/handler-guards.risp) reads two
labels. If the first is empty and the backup is nonempty, `show` swaps
them and calls itself. A second swap would require the same backup to
be both empty and nonempty.

```sh
check=.lake/build/bin/handlerCheck
src=examples/handler-guards.risp
target/debug/risp emit "$src" > target/guards.rs
"$check" terminates "$src" target/guards.rs main --depth 3
"$check" trace "$src" target/guards.rs main --depth 3 --input "$(printf '\n備考')"
```

Depth 3 covers `main`, `show` and the one possible recursive call.
The certificate covers **every pair of labels**. Only the trace uses
the sample input. It resumes both reads, prints `備考`, then logs
`backup` and `first` to stderr as the two resumptions return. Try depth 2
on the same input to see the cutoff.

The checker first tries direct inspection. If that is inconclusive, it
gives each successful read a fresh name and remembers the outcome of
each `string-equal` along the current path. It follows aliases, propagates
literal values and cancels common prefixes and suffixes of concatenations.
If `x` and `y` concatenate to `""`, both must be empty.
A closure or resumed computation can use facts about a captured string.
Reading the same file again gives a fresh value, which can equal or
differ from the first.

[Lean proves](../../../spec/verification.md#termination-for-every-input)
that pruning a contradictory path preserves every real execution.
The string solver decides whether each branch agrees with all earlier
comparisons. Every signal test keeps both outcomes. Both inspectors
traverse subtrees without a node budget. [The regression tests](HandlerTreeTests.lean)
check 131,071 nodes and detect a cutoff at the very last leaf.

#### Repeated strings and concatenation

[handler-equations.risp](../../../examples/handler-equations.risp)
doubles a drum cue only when two copies of it spell `ドンドン`.
The only matching cue is `ドン`. After that one recursive call, doubling
the new cue would produce four beats. No input can trigger a second call.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-equations.risp
target/debug/risp emit "$src" > target/equations.rs
"$check" terminates "$src" target/equations.rs main --depth 3
"$check" trace "$src" target/equations.rs main --depth 3 --input 'ドン'
```

The first check prints `verified` without any input. The trace creates
token 0, reads the cue, resumes token 0, prints `ドンドン` and logs `played`
to stderr. Depth 2 reaches a cutoff on this input. Add `--partial-write 1 7`
and `--state` to the depth-3 trace to see a failed write preserve the
first seven bytes and skip the log.

Here `++` stands for `string-concat` and each variable denotes one read.

| Comparison | What the checker can infer |
|---|---|
| `x ++ x = y ++ y` | The first halves have equal length and text, so `x = y`. |
| `x ++ "a" ++ x = y ++ "b" ++ y` | Impossible. The left has an odd number of `a` characters, the right an even number. |
| `x ++ "abc" = "acb" ++ x` | Impossible. No cyclic rotation of `"abc"` spells `"acb"`. |
| `x ++ y ++ x = "😺a😺"` | If `x` is nonempty, `y` must be `"a"`. Otherwise `y` can be the whole string. |
| `x ++ x = y ++ y ++ y` | Different inputs can work, for instance `x = "aaa"` and `y = "aa"`. |

For an ambiguous split the checker carries each possible choice through
the other comparisons. It can discard a branch only when every choice
contradicts the facts.

#### Complete string decision

[handler-complete.risp](../../../examples/handler-complete.risp)
prints two copies of a label separated by a slash. Its recursive branch
requires the same label to match two strings with a 128-character common
prefix. One ends in `ab` and the other ends in `ba`. No input matches.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-complete.risp
target/debug/risp emit "$src" > target/complete.rs
"$check" terminates "$src" target/complete.rs main --depth 2
"$check" trace "$src" target/complete.rs main --depth 2 --input '猫'
lake env lean tools/verify/artifact/StringEquations.lean
```

The certificate covers all labels. The sample trace resumes token 0,
prints `猫/猫` to stdout and logs `paired` to stderr. If the two endings
are identical, the label matching that common string causes a real loop.

[The solver](../../../spec/verification.md#deciding-string-equations)
answers whether any assignment of strings satisfies the comparisons on
a path. When quick checks miss an answer, it searches by increasing
witness length up to a bound proved sufficient in Lean. There is no
fixed split limit. Difficult cases can take impractical time or memory.
A complete decision on a path does not imply termination of the program.

### Supported source fragments

Each reader must consume the entire file. The checker requires the indicated
declaration order. Identifiers, literal data and byte positions come from
the source.

| Example | Accepted structure |
| --- | --- |
| [handlers.risp](../../../examples/handlers.risp) | Nullary producers with `String → Unit` and `() → String` operations. Handled entries call an earlier producer and tail-resume. They can read a line, print, discard a message or write to a captured path. |
| [resume.risp](../../../examples/resume.risp) | One `String → Unit` operation. A U32 producer performs one or more literal requests with optional output. A handler uses a direct addition around `resume`, or binds its answer to print, return or add to it. An optional display function formats the result. |
| [handler-callbacks.risp](../../../examples/handler-callbacks.risp) | One operation takes and returns a `(Fn (String) Unit)`. A factory passes a named function and can return it, decorate it, or return a closure writing to a captured path. A consumer can use literals or input lines. |
| [handler-round-trip.risp](../../../examples/handler-round-trip.risp) | One handler sends a callback, replies with a closure prefixing its input, invokes the reply on a literal or input line and runs an output action after resumption. Either the payload or the suffix can own the path. |
| [handler-nested.risp](../../../examples/handler-nested.risp) | A nullary Unit `main` with blocks and nested handlers for any number of `String → Unit` operation keys. Each scope has one clause. Requests before or after its single `resume` can print, report to stderr or delegate to another handler. |
| [handler-recursive.risp](../../../examples/handler-recursive.risp) | The nested grammar also allows countdown producers declared before `main`. A producer tests a U32 for zero, prints a literal at zero, otherwise sends its decimal value and tail-calls itself with wrapping addition of 4294967295. |
| [handler-tree.risp](../../../examples/handler-tree.risp) and [handler-mutual.risp](../../../examples/handler-mutual.risp) | Functions with any number of owned `Unit`, `U32`, `Bool` and `String` parameters and one such result. Forward references, direct and mutual recursion, multiple calls, non-tail calls, branches, blocks, bindings and nested handlers are allowed. |
| [handler-higher.risp](../../../examples/handler-higher.risp) and [handler-higher-mutual.risp](../../../examples/handler-higher-mutual.risp) | Nested `Fn` types in parameters and results, `fn-val`, capturing `lambda`, and `invoke`. Callbacks can cross recursive edges, return more callbacks, perform handled operations and be saved for work after `resume`. |
| [handler-generic.risp](../../../examples/handler-generic.risp) | Explicit type parameters, optional `Copy` bounds, generic recursive calls and instantiated function values. |
| [handler-multi.risp](../../../examples/handler-multi.risp) and [handler-pipeline.risp](../../../examples/handler-pipeline.risp) | Multiple typed operations, arbitrary arity, callback arguments and replies, and non-tail resumption with a transformed answer. |
| [handler-contexts.risp](../../../examples/handler-contexts.risp) | Two calls to the same worker with callbacks of the same type and separate handlers. |

For the nested grammar, pass a U32 literal to each producer. Use
`(drop (visit 3))` for a non-final call in a block. Each clause can use
its String argument at most once. Write a single transfer as
`(resume k (unit))` and use `begin` when adding other actions.

For a general recursive group, declare parameters as `(T)` or `(T Copy)`.
Use `((inst deliver T) ...)` for an explicit call and `(fn-val deliver U32)`
for an instantiated callback. Choose a wrapper with concrete types as the
entry. Lambda annotations, captures, operation signatures and non-tail
handler answers need concrete types, which can include nested `Fn` types.

A handler can have several clauses. Write one direct `(resume k reply)`
per clause. The reply matches the operation's result. For non-tail use,
bind a non-Unit answer with `(let value (resume k reply))`, then return the
same answer type as the protected expression. Leave Unit answers unbound.
The prefix accepts Unit actions or explicit `drop`. The suffix can bind
additional locals. Branch-specific transfers, capturing the token and
using it twice are rejected. The prefix, reply and suffix run outside
all sibling clauses. The resumed body runs inside the shared handler.

The group reader accepts `add`, `is-zero`, `format-u32`, `string-concat`,
`string-equal`, `string-tail`, `print`, `eprint`, `read-line`, `read-file`, `write-file` and
`signal-pending`. Pass arguments in declaration order, including `unit`
for Unit and `true` or `false` for Bool. For a `Fn` parameter, supply the
name of a module function of the required signature, such as `--arg output`.
To test a captured closure, construct it inside a Risp wrapper and trace
the wrapper. Only functions that handle all
their operations can run independently. An open helper such as `ping`
can run inside a handler. A module with an open `main` is rejected.

### What Lean proves

[HandlerValidation.lean](../../../compiler/lean/HandlerValidation.lean)
connects accepted source and target bytes to checked entries. Each extended
reader supplies a direct source interpretation, a target program using
handler frames and a proof relating them. For every selected entry and
stage, `checked_execution` proves report equality with any shared host and
control observer. `checked_world` specializes this result to input, files,
streams, signal schedules and host faults. `checked_linearity` proves the
one-shot discipline. `checked_effects` bounds both traces by the row
returned by the checker, including failed requests.

[HandlerComposition](../../../compiler/lean/HandlerComposition.lean)
covers lexical clauses, nested handlers and mutually recursive calls.
The [nested reader](../../../compiler/lean/HandlerNestedSyntax.lean)
accepts a subset of this model. For that subset,
[HandlerNested](../../../compiler/lean/HandlerNested.lean) proves the
countdown order under any enclosing stack and shows that accepted
entries finish with a value or an error.

For general groups, [the reference graph](../../../compiler/lean/HandlerGroupCalls.lean)
starts at an entry and its external callback arguments.
[Value flow](../../../compiler/lean/HandlerGroupFlow.lean) tracks sets of
callback names for each argument position, return, lambda capture, operation
payload, reply and resumed answer. [The row solver](../../../compiler/lean/HandlerGroupRows.lean)
checks the body in each reachable argument context. Creating a closure
leaves its body's effects latent. An invocation includes evaluation of
the callee and arguments and the rows of the possible callees at that site.

The analysis joins branches, repeated captures at one lambda and payloads
or replies for the same operation key. A callback supplied externally can
be any matching concrete named function. These joins can widen a row.
The reader reports stage zero. Query a wrapper that invokes a returned
function to include the invocation effects.

[The renderer](../../../compiler/lean/HandlerGroupRender.lean)
proves that numeric function IDs resolve to their source definitions,
including forward calls across lifted handlers and closures. The
`checked_higher_order` theorem recovers the same parsed module and solution
from the checked entry. It applies `checked_recursive`, which
compares lexical evaluation with the linked handler stack for every
argument vector and call depth. Both have the same finite observations,
even for an endless cycle. Every prefix respects the inferred row and
one-shot bound. Completed runs agree across different depths, including
on errors, as detailed in [the proof guide](../../../spec/verification.md#translation-validation).

[HandlerSimulation](../../../compiler/lean/HandlerSimulation.lean)
also compares different hosts that agree on the inferred effects.
For a row containing only `print` and `eprint`, the initial files and
stdin can differ. Under the same schedule, passive control hooks and
equal initial output streams, both runs produce the same events and
output. Each preserves its own disk and unread input.

The proof gives the validated Rust text the semantics of its renderer.
The Rust toolchain, its execution of that text, the host implementation
and the connection to the production Risp reader and interpreter remain
trusted. The suite checks those boundaries with live compiler output,
damaged translations, and [three-way comparisons](handler-traces.rs)
of control events, requests and final bytes. It also verifies 13
lifted handler control images and rejects token captures in the callback and suffix.

## Maintaining the fixtures

Each JSONL record is an array of strings. The runner checks the record count
and reports the file and line of a failed assertion. Update the corresponding
count when adding cases.

| File | Fields |
| --- | --- |
| `calls.jsonl` | Case name, source location or inline module, expected value, entry and arguments. `spec` selects the named kernel example. |
| `control.jsonl` | Expected acceptance and source text or example path. |
| `contracts.jsonl` | Signature profile, expected acceptance and source. The runner expands program references such as `@lf/file-write.risp@` to source text and contract references such as `@lf/contracts/file-write.risp@` to the staged LF declarations. |
| `io.jsonl` | Ordered operation and operands, as described below. |
| `handlers.jsonl` | The same operations for handler modules and scripts, including source and target mutations. |

In I/O cases, `@/` denotes the temporary directory. `write` and `read` take a
path and its contents. `emit` takes an output path and arguments to risp.
Each `mutate` replaces one unique fragment in the most recent pristine
emission. `compile` takes a source, mode and output. `lean` runs a Lean file.

`pass` and `reject` take the expected output or error fragment followed by a
program and arguments. `!differs` requires rejection before artifact comparison.
`execute` takes status, stdin, stdout, stderr, working directory selector,
program and arguments. `@invalid-utf8@` represents one invalid argument byte.
`effects` and `row` take an expected effect row and query arguments. Both
compare the compiler and Lean analyzers. `row` also checks the explicit bound.
