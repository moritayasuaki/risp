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
