# Inspect the compiler in Risp

The [driver](compile.risp) and [passes](pipeline.risp) are Risp programs. The compiler uses [CMTT preparation](../stdlib/cmtt/README.md#whole-program-preparation) to check the complete source, construct code and replay inline LF proofs. The existing Risp binary checks ordinary code and LF. You can inspect every boundary without installing a target toolchain.

## See a generator produce another generator

Run these commands from the repository root. Set `RISP` if the child checker is somewhere other than `target/debug/risp`.

```sh
target/debug/risp compiler/compile.risp compiler/examples/advance.risp
```

The default output is one `(compilation ...)` tree. Follow the name `advance` through the [source](examples/advance.risp).

1. The source box declares `a` before `b`. The closure supplies `((b 2) (a 1))`. Elaboration orders these by name, yielding `(splice (U32 U32) U32 offset 1 2)`.
2. Phase 0 builds a helper and a closed generator. The root `(advance __cm-package-1)` points to the generator. Its result type is `(Code (U32) U32)`.
3. Phase 1 runs the generator. It computes `step` as `3` and lifts it into code. The parameter `x` stays open until runtime.

```sh
target/debug/risp compiler/compile.risp compiler/examples/advance.risp --phase 1
```

```risp
(phase 1
  (packages
    (def __cm-package-2 () () U32 3)
    (def __cm-package-3 () ((x U32)) U32
      (add (add x (add 4294967295 1)) (__cm-package-2))))
  (roots (advance __cm-package-3)))
```

Each snapshot shows the packages allocated during that phase and the current roots. Package numbers are stable across phases. A definition can refer to an earlier package. Linking keeps reachable packages, adds the public wrapper and drops the build-only helpers. In the optimized module, wrapping addition turns `(add 4294967295 1)` into zero and the body becomes `(add x (__cm-package-2))`.

## Choose a boundary

| Option | Output |
| --- | --- |
| `--emit pipeline` | Source, staged form, each build phase, residual and optimized code. Ordinary input starts at the runtime boundary. |
| `--emit staged` | Checked `(staged N ...)` with `code` and positional `splice`. No generator runs. |
| `--phase N` | Snapshot after build phase N, starting at 0. Stops before the next generator runs. |
| `--emit residual` | Linked, checked runtime Risp. |
| `--emit optimized` | Checked Risp after [local folding](passes/fold.risp). |
| `--emit lowered` | Executable [A-normal Risp](passes/lower.risp) with typed temporaries and branch-local bindings. |

Use `--view sexpr` for indented syntax or `--view compact` for one line per form. Both can be read back as syntax trees. The indentation in `--view outline` shows nesting for human readers.

Use `-` to read stdin. The staged, residual, optimized and lowered forms can re-enter the pipeline. For example, this prints `(word 42)`.

```sh
target/debug/risp compiler/compile.risp compiler/examples/open-code.risp --emit staged --budget 0 |
  target/debug/risp compiler/compile.risp - --emit lowered |
  target/debug/risp run - advance '(word 39)'
```

Raw files use the [CMTT reader](../stdlib/cmtt/reader.risp). Supply a single executable `contextual` or `staged` envelope, or ordinary definitions, views, effect declarations and exports. An envelope may use top-level runtime imports. Names and aliases resolve relative to the source file, or the working directory for stdin. The static and phase views check every template against the same imports. A standalone staged view rebases those paths for stdin. Residual and later views contain linked definitions with an explicit export list. Ordinary compiler input and proof bundles still require closed modules. To inspect a trusted Risp function returning a `Datum`, explicitly name it. **This option executes the producer** with the interpreter's normal permissions.

```sh
target/debug/risp compiler/compile.risp lf/library/examples/nested-context.risp --producer declarations --phase 0
```

All written templates are checked, including untaken branches. The default `--budget 1000000` covers generator evaluation across all exports and phases. For `--producer`, CMTT first prepares the producer module, including any inline LF. A staged producer and the program it returns each get the requested generator budget. Calling the trusted producer, checking and runtime execution are outside those budgets. Exhaustion returns an error before printing a partial result.

## Compile a file with inline LF

```sh
target/debug/risp compiler/compile.risp examples/generated-inc.risp --emit lowered |
  target/debug/risp run - inc '(word 41)'
```

This prints `(word 42)`. Whole-program preparation checks the inline theorem about `inc` before optimization and lowering. All complete outputs, including proof bundles, reuse the normalized program, phase snapshots and linked forms from the same generator run. An inline proof failure stops compilation and reports the original source location. The native linker still disallows inline LF in ordinary modules with explicit exports.

The `source` step preserves the order of all forms, including LF. Runtime steps use the checked executable forms with private helpers hidden. A certificate commits to the complete source tree, so changing even a valid inline declaration requires fresh certification. The partial views `--emit staged` and `--phase N` reject files with inline LF because those views stop before final proof replay.

## Work with the trees

Use [`compile-source`](pipeline.risp) with the original text, a U32 budget and an emit name to preserve input coordinates. For tree inputs use `core-read` from the CMTT reader to get a `(List Json)` of syntax trees. The reader represents tokens by their original spelling and lists as arrays. [compile-forms](pipeline.risp) takes the trees, a U32 budget and an emit name. [compile-phase](pipeline.risp) takes the same input with a U32 phase index instead of the emit name. These functions return a `Result` containing forms or one phase tree. Only the [printer](print.risp) chooses a layout.

The folder preserves operand evaluation, keeps opaque syntax such as quotes intact and restricts constant branch elimination to simple scalar arms. Lowering supports monomorphic U32, Bool and Unit functions, immutable bindings, `drop`, `begin`, `if`, `add`, `is-zero` and direct calls, including recursion. It evaluates strict arguments once in order. Unsupported lowering returns an error. The [tests](tests/staging) compare executions and inspect intermediate trees.

## Produce and replay LF proofs

For public unary affine U32 functions, use `--proof` to generate a [bundle](proofs/bundle.risp) with LF evidence for each step. Replay it against the same source and phase boundary.

```sh
target/debug/risp compiler/compile.risp examples/generated-inc.risp --emit residual --proof |
  target/debug/risp compiler/compile.risp examples/generated-inc.risp --emit residual --check-proof -
```

The expected result is `Verified 4 stages`. The checker reconstructs the input, normalized generator, phase snapshot and residual module. The [affine checker](proofs/affine.risp) submits each witness to CMTT for ordinary LF checking. The proof covers the reflected word expressions. It assumes the Risp code that extracts them correctly models each step.
