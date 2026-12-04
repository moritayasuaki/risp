# risp

risp is a scripting language for people who want to review what AI-generated code will do before they run it. A person or an AI can write the function, and a reviewer can state the behavior it must preserve. The same parenthesized source, with explicit parameter and return types, is readable as text and easy for tools to parse. Run it as a script or compile it to a native executable.

Draft 0.9 supports explicit ownership and borrowing, typed staged generation, and a logical framework (LF) for writing machine-checked proofs. [Kernel specification](spec/risp-kernel-spec.md) · [Command-line reference](spec/risp-command-line.md)

## Try the desktop editor

If risp is installed with desktop support, run `risp edit`. To try it from a fresh checkout, install FLTK 1.4+ (`brew install fltk` on macOS), Rust with Cargo, and a C++17 compiler. From the repository root, run:

```sh
cargo run --locked --offline -p risp-interpreter --features desktop-editor -- edit
```

The **Definitions** pane opens with the function below and a call to `(hello)`. Click **Run** (⌘R on Mac, Ctrl+R on Linux) to print the greeting. In **Interactions**, enter `:effects (hello)` to see `(print)`. Change the greeting in **Definitions** and run it again to see your edit take effect. [Editor walkthrough](spec/tooling.md#use-the-graphical-editor)

```lisp
(def hello () () Unit
  (print "Hello, world!"))
```

Run `cargo run --quiet --offline -p risp-interpreter -- run examples/hello-world.risp hello` to print the greeting directly. The runtime also supports stderr, line input, UTF-8 files and cooperative interrupt and shutdown handling. For monomorphic higher-order I/O programs, Lean checks the emitted Rust and proves that the interpreter and compiled target issue the same ordered requests. Inferred effect rows can depend on callback parameters. For a factory, `risp effects FILE NAME` reports the effects of obtaining the callback, and `--stage 1` reports the effects of invoking it. A returned lambda can keep an immutable argument such as the caller’s file path. [Strings and host I/O](spec/risp-host-io.md)

## Review a generated function

Suppose an AI changes `writer`, a function that accepts a path and returns a callback. A reviewer wants to know when the file can change and what will be written there. From the checkout, run these checks before executing the function.

```sh
risp check --json examples/factory-io.risp
risp effects examples/factory-io.risp writer             # (eprint)
risp effects examples/factory-io.risp writer --stage 1   # (write-file)
risp prove examples/factory-io.risp lf/writer-factory.lf # Proved (writer-logs-then-writes)
```

The first effect row describes creating the callback. The second describes invoking it. The LF contract also checks **whose path and whose text** the callback uses. Swapping the arguments in `(write-file path text)` leaves both rows unchanged and makes the proof fail. A reviewer can keep the contract fixed across revisions. Tools can read the results of both `check` and `prove` as JSON. [Writer source](examples/factory-io.risp) · [Contract](lf/writer-factory.lf)

Open `risp edit examples/factory-io.risp` in the desktop editor. Click **Run** to load the definitions, then enter `:effects (writer "notes.txt")` in **Interactions** to inspect creation without touching the file. For example-based tests, write test functions in risp and run `risp test`. The separate experimental structured editor can also show what type or proof belongs at an unfinished expression and which names are in scope there. [Desktop walkthrough](spec/tooling.md#use-the-graphical-editor) · [Script tests](spec/script-tests.md) · [Structured editing](draft/README.md#opening-a-draft)

## Check a generator before it runs

Typed staging lets a risp program build a specialized function from a template. `risp analyze` checks types and ownership in every written template, including ones in branches the generator never selects. In the increment example, the generator supplies the constant `1` at build time and leaves `x` as a runtime argument. You can read the generated risp and check its LF theorem that `inc(41) = 42`. [Generator and theorem](examples/generated-inc.risp) · [Generated risp](examples/generated-inc.residual.risp)

```sh
risp analyze examples/generated-inc.risp
risp residual examples/generated-inc.risp
risp check examples/generated-inc.risp
```

## Everyday scripts

To run a script with access to selected files, use `risp restricted`. To check a separately authored LF contract against a risp function, use `risp prove PROGRAM CONTRACT.lf`. The walkthrough includes a CSV conversion, a denied write, and a theorem covering every 32-bit input. [Restricted scripts and function proofs](spec/restricted-scripts.md)

A script starts at `main` and receives ordinary command-line strings. This example reads stdin, writes lines containing `ERROR` to stdout, and prints their count to stderr.

```sh
cargo build --locked --offline -p risp-interpreter
printf '%s\n' 'ready' 'ERROR disk full' | target/debug/risp examples/log-filter.risp
target/debug/risp effects examples/log-filter.risp main
```

The two streams contain `ERROR disk full` and `1`, respectively. The inferred effect row is `(print eprint next-line)`. For a file-processing example, run `target/debug/risp examples/csv-to-json.risp input.csv output.json`. It imports two standard modules and preserves quoted and multiline CSV fields. [Script reference](spec/scripting.md) · [Worked examples](examples/README.md)

To back up a tree of log files, run `target/debug/risp examples/backup-files.risp 'logs/**/*.log' backup`. Risp can also rename files or directory trees and remove files or empty directories. [Backup example](examples/backup-files.risp) · [Filesystem operations](spec/risp-host-io.md#filesystem-behavior)

| To do this | Try this |
| --- | --- |
| Calculate with signed integers, binary64 floats or Gregorian dates | `risp examples/shift-date.risp 2024-03-01 -1` prints `2024-02-29`. [Numbers and dates](spec/numbers-dates.md) |
| Read a large file one record at a time | `risp examples/stream-json.risp people.json` emits one JSON value per line. Callbacks can also consume CSV or newline-delimited JSON and stop early. [Streaming](spec/streaming.md) |
| Search text, fetch a URL or save a note | Use `regex-find`, import `std/http` or run `risp examples/record-note.risp notes.sqlite "milk"`. [Regex, HTTP and SQLite](spec/library-clients.md) |
| Handle errors and transform collections | Use `let-ok` to propagate a failed operation, and `list-map`, `list-filter`, `list-fold` or stable `list-sort-by` to process values. [Results](spec/results.md) · [Collections](spec/collection-helpers.md) |
| Process binary data or pipe commands | Use `Bytes`, raw file and stream operations, and `run-pipeline` to connect concurrent processes. [Binary I/O and pipelines](spec/binary-pipelines.md) |
| Try an expression or share a library | Run `risp repl`, search with `risp pkg search`, or install a release with `risp pkg add text-lines@1.0.0`. [REPL and packages](spec/tooling.md) |

These examples use `risp` on your path. After a local build you can substitute `target/debug/risp`. Use `risp build examples/record-note.risp -o record-note` to produce an executable for a compatible machine. The interpreter and deployed executables use platform libcurl and SQLite for the standard clients. [Deployment](spec/tooling.md#build-an-executable-to-share)

For a recent-file backup, run `risp examples/backup.risp --since 24h --dry-run '*.log'` from the checkout. To copy the selected files, replace `--dry-run` with `--output saved`. The everyday guide also includes timestamped logs, bounded child processes, HTTP response fields, and tests for a script of your own. [Everyday scripting](spec/everyday-scripting.md)

## Build and run

For everyday development, install Rust and Cargo with edition 2024 support, Lean 4.32.1 with Lake, a native C toolchain, libcurl, and SQLite. To build the graphical editor, add FLTK 1.4+ and a C++17 compiler. The checkout builds offline once the tools are installed. [Desktop installation](spec/tooling.md#use-the-graphical-editor)

```sh
make check-dev
target/debug/risp run ownership/last-use.risp last-use
target/debug/risp run lf/return-proof.risp inc '(word 41)'
```

The two calls print `(word 3)` and `(word 42)`. Running `target/debug/risp check ownership/write-before-read.risp` exits with `StaticError` because the later read keeps the shared borrow live across the write.

`make check-dev` builds the interpreter and uses Risp to run the workspace tests, the Risp editor and library tests, the Lean proof build, and a comparison of Lean and Risp string handling. For just the executable, run `cargo build --locked --offline -p risp-interpreter`. The full release check, `make check`, additionally uses Python 3.10+ and Z3 for the legacy checkers. [Development script](tools/dev-check.risp)

The [worked examples](examples/README.md) take a function from an editor hole to an interpreted result and a verified Safe Rust translation.

## Bootstrap risp with risp

Run `make bootstrap` to build the core compiler written in risp. It compiles its own source twice. The build checks that the two generations produce byte-identical Rust source and native executables, then compares programs built by the final compiler with the interpreter. The resulting compiler is `target/bootstrap/stage3/rispc`. [Bootstrap guide and hello world example](bootstrap/README.md)

## Specifications and implementations

| Component | Specification | Implementation |
|---|---|---|
| Reader, core and ownership | [Kernel §§1–7, 10–11](spec/risp-kernel-spec.md) | [Kernel crate](kernel/src/lib.rs), [flow analysis](kernel/src/flow.rs), [runtime machine](kernel/src/runtime.rs) |
| Staging and proofs | [Kernel §§13–18 and 23](spec/risp-kernel-spec.md), [canonical replay height](risp-replay-fuel.md) | [Staged preparation](interpreter/src/stage.rs), [LF checker](interpreter/src/lf.rs) |
| Interpreter and host calls | [Interpreter §§19–20](spec/risp-interpreter-spec.md) | [Preparation and invocation API](interpreter/src/lib.rs), [portable values](interpreter/src/host.rs) |
| Compiler | [Compiler §§8–9](spec/risp-compiler-spec.md) | [Rust emitter](compiler/src/lib.rs), [verified translations and native checks](compiler/README.md) |
| Editor | [Desktop walkthrough](spec/tooling.md#use-the-graphical-editor), [structural editing](spec/risp-editor-spec.md), [snapshot format](spec/risp-draft-interchange.md) | [Desktop editor in risp](interpreter/editor/editor.risp), [headless editor commands](draft/README.md) |
| Standard library | [Library §24](spec/risp-standard-library-spec.md) | [Ordinary Risp definitions](stdlib/core.risp), [All-input machine contracts](stdlib/SpineMachine.lean) |
| Typed lookup extension | [Module and variant profile](lookup/risp-typed-lookup-spec.md) | [Lookup crate and examples](lookup/README.md) |

Ordinary scripts can import the standard definitions with `(import "std/core")`. A staged module can include them once in its `base`. The typed lookup extension has its own executable and profile.

## Verification

`cargo test --locked --offline --workspace` exercises the Rust implementation. `lake build` elaborates the Lean libraries and builds the proof tools. `make check` also exercises the Python examples, Z3 obligations and negative controls, editor integration, Lean certificates, damaged traces, and compiled native calls. See the [verification record](spec/verification.md) for the commands, versions and scope of the results.

The reader accepts UTF-8 inside string literals and ASCII elsewhere. Punctuation such as `?` and `!` is valid in strings and comments and rejected in identifier spellings, including quoted symbols. Editor holes live in revisioned trees. Staging checks unselected written branches and preserves the public map through generation. Proof replay measures derivation height, and a bounded host invocation counts runtime steps through cleanup. These distinctions are part of the published Draft 0.9 semantics.
