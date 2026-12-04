# Risp

Risp Draft 0.9 is a Lisp with explicit ownership and borrowing, typed staged generation, and a static λΠ proof language. The `risp` executable checks a whole module, interprets portable calls and emits standalone Safe Rust. Start with the [kernel specification](spec/risp-kernel-spec.md) for the language and the [command-line and host interface](spec/risp-command-line.md) for running it.

## Hello, world!

```lisp
(def hello () () Unit
  (print "Hello, world!"))
```

Run `cargo run --quiet --offline -p risp-interpreter -- run examples/hello-world.risp hello` to print the greeting directly. The runtime also supports stderr, line input, UTF-8 files and cooperative interrupt and shutdown handling. For monomorphic higher-order I/O programs, Lean checks the emitted Rust and proves that the interpreter and compiled target issue the same ordered requests. Inferred effect rows can depend on callback parameters. For a factory, `risp effects FILE NAME` reports the effects of obtaining the callback, and `--stage 1` reports the effects of invoking it. A returned lambda can keep an immutable argument such as the caller’s file path. [Strings and host I/O](spec/risp-host-io.md)

## Everyday scripts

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

Use Rust and Cargo with edition 2024 support for the verification suite, Lean 4.32.1 with Lake, Python 3.10 or later, a C11 compiler available as `cc`, linkable libcurl and SQLite, and Z3. The Rust crates use local dependencies and the Lean package uses the installed standard library. The checkout can build offline once those tools are available.

```sh
make setup
make build
target/debug/risp run ownership/last-use.risp last-use
target/debug/risp run lf/return-proof.risp inc '(word 41)'
make check
```

The two calls print `(word 3)` and `(word 42)`. Running `target/debug/risp check ownership/write-before-read.risp` exits with `StaticError` because the later read keeps the shared borrow live across the write.

`make setup` creates a local Python environment and reports the selected tools. Use `make setup PYTHON=/path/to/python3` to select a Python installation on a new checkout. For just the executable, run `cargo build --locked --offline -p risp-interpreter`. An Elan installation can install the release named in `lean-toolchain`. The full gate is `python3 -B verify.py --require-all`.

The [worked examples](examples/README.md) take a function from an editor hole to an interpreted result and a verified Safe Rust translation.

## Specifications and implementations

| Component | Specification | Implementation |
|---|---|---|
| Reader, core and ownership | [Kernel §§1–7, 10–11](spec/risp-kernel-spec.md) | [Kernel crate](kernel/src/lib.rs), [flow analysis](kernel/src/flow.rs), [runtime machine](kernel/src/runtime.rs) |
| Staging and proofs | [Kernel §§13–18 and 23](spec/risp-kernel-spec.md), [canonical replay height](risp-replay-fuel.md) | [Staged preparation](interpreter/src/stage.rs), [LF checker](interpreter/src/lf.rs) |
| Interpreter and host calls | [Interpreter §§19–20](spec/risp-interpreter-spec.md) | [Preparation and invocation API](interpreter/src/lib.rs), [portable values](interpreter/src/host.rs) |
| Compiler | [Compiler §§8–9](spec/risp-compiler-spec.md) | [Rust emitter](compiler/src/lib.rs), [verified translations and native checks](compiler/README.md) |
| Editor | [Editor §§21–22](spec/risp-editor-spec.md), [snapshot format](spec/risp-draft-interchange.md) | [Headless editor](draft/draft.py), [editor commands](draft/README.md) |
| Standard library | [Library §24](spec/risp-standard-library-spec.md) | [Ordinary Risp definitions](stdlib/core.risp), [All-input machine contracts](stdlib/SpineMachine.lean) |
| Typed lookup extension | [Module and variant profile](lookup/risp-typed-lookup-spec.md) | [Lookup crate and examples](lookup/README.md) |

Ordinary scripts can import the standard definitions with `(import "std/core")`. A staged module can include them once in its `base`. The typed lookup extension has its own executable and profile.

## Verification

`cargo test --locked --offline --workspace` exercises the Rust implementation. `lake build` elaborates the Lean libraries and builds the proof tools. `make check` also exercises the Python examples, Z3 obligations and negative controls, editor integration, Lean certificates, damaged traces, and compiled native calls. See the [verification record](spec/verification.md) for the commands, versions and scope of the results.

The reader accepts UTF-8 inside string literals and ASCII elsewhere. Punctuation such as `?` and `!` is valid in strings and comments and rejected in identifier spellings, including quoted symbols. Editor holes live in revisioned trees. Staging checks unselected written branches and preserves the public map through generation. Proof replay measures derivation height, and a bounded host invocation counts runtime steps through cleanup. These distinctions are part of the published Draft 0.9 semantics.
