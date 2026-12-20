# Running a Draft 0.9 program

This binding makes the §19 host constructors and result classes usable from a shell. Program text follows the kernel grammar. A host value is a separate command-line argument. Shell quoting keeps a compound value in one argument.

## Script entry points

```text
risp FILE [ARG]...
risp run FILE -- [ARG]...
risp tasks [ARG]...
risp emit-script FILE
risp build FILE [-o EXECUTABLE]
risp restricted FILE [--read PATH] [--write PATH] [--write-once PATH] [--stderr] [--json] -- [ARG]...
risp build-restricted FILE [-o EXECUTABLE]
```

Restricted scripts and their native executables require caller-supplied grants for text file access and guest stderr. [Restricted scripts and function proofs](restricted-scripts.md)

Each invocation forwards raw UTF-8 arguments to the public `main`. It may take zero arguments, a fixed sequence of strings, or one `(List String)`. A `Unit` result exits with status zero. A `U32` result returns its low eight bits as the status. A `(Result Unit)` or `(Result U32)` uses its successful payload as above. A failure writes its diagnostic and LF to stderr and exits 1. `emit-script` produces standalone Rust that reads argv at runtime. A leading `#!/usr/bin/env risp` is accepted. Use `risp run FILE NAME` for a named portable call. [Script types, imports and examples](scripting.md)

## Project tasks

`risp tasks [ARG]...` invokes the public `main` of `./tasks.risp` with the supplied arguments and returns its script exit status. The CLI looks only in the current directory. Missing files fail immediately. Only use this shorthand in a trusted project. The file runs with normal script access even when given `--help` or `--dry-run`. The project defines the meaning of those flags.

In this repository, use `cargo tasks list` to bootstrap from source. The [development graph](../tasks.risp) supports `build`, `test`, `check-dev`, `--dry-run` and [other tasks](../examples/task-runner/README.md#develop-risp).

## Source preparation

Use `risp prove PROGRAM CONTRACT.lf` to check a plain LF file against the program's public functions. A successful run prints the theorem names. `risp prove --json PROGRAM CONTRACT.lf` reports them in a `theorems` array or emits a versioned diagnostic and exits nonzero. Both inputs are filenames. [Prove an arithmetic property](risp-kernel-spec.md#prove-a-function-property-for-every-word) · [Prove what a returned writer does](risp-kernel-spec.md#prove-what-a-returned-writer-does)

Run the [repository's contract modules](../lf/contracts) as ordinary Risp scripts from the checkout root. For example, `target/debug/risp lf/contracts/word-contract.risp --json` stages the contract and invokes `prove` on `lf/word-property.risp`. Append a program path to check another implementation. Use `--emit` alone to print the generated LF. The scripts use `target/debug/risp` by default for child processes. To use an installed executable throughout, run `RISP=risp risp lf/contracts/word-contract.risp`.

`risp control-certificate FILE` emits the resolved program's continuation-use certificate as a Lean file. Build `ContUse` with Lake and run `lake env lean` on that file to independently check each CPS function's normal exits. [Control rules](risp-host-io.md#linear-continuations) · [Independent checker](../compiler/lean/ContUse.lean)

Run `risp test` to discover public test functions in the project’s `tests/` directory. To select a file or directory explicitly, use `risp test PATH`. [Writing and running script tests](script-tests.md)

Run `risp repl` to evaluate expressions or inspect their types and effects interactively. Use `risp pkg search` and `add` for named installs, `pkg publish` to create a static registry, and `risp build` to produce a deployable executable. [REPL commands and package examples](tooling.md)

```text
risp check FILE
risp analyze FILE
risp describe FILE
risp effects FILE NAME
risp residual FILE
risp origins FILE
risp metadata FILE
risp emit FILE
```

Each command accepts a path or `-` for standard input. `check` prepares the complete file, including all LF blocks, and prints `Ready (public-name ...)`. Programs can have zero public definitions. Ordinary definitions and staged base definitions and exports determine the public map. A guessed private name fails host lookup.

`effects` prints the inferred host-operation row of a public function in a stable order. For example, `risp effects examples/text-io.risp echo` prints `(print next-line)`. An empty row is `()`. The check follows calls through recursion, both arms of a branch, and possible indirect targets. [Effect inference and soundness](risp-host-io.md#checked-io-behavior)

`analyze` checks the written executable forms, including core ownership in every template. It returns `Analyzed (public-name ...)` before build-time evaluation and proof replay. The headless editor uses this distinction when checking an edit. On final preparation, `describe` returns a single JSON object with the public names, residual text and origins from the same build. `residual` prints the prepared ordinary kernel forms after LF erasure. A staged module contains base definitions, reachable package helpers in allocation order, and public forwarding definitions in export order.

`origins` prints a JSON array for a prepared build. Each entry names a base definition, constructed template, lift or export and gives its half-open byte range in the input. Generated calls carry the target package name and the range of the associated splice or generator. One package may have several callers. The editor joins these offsets to its expanded tree paths and source decisions. Reopening the residual text as a new core module gives it that text's ordinary top-level visibility.

`emit` outputs the prepared executable module as a Safe Rust library. `metadata` produces the independent §9 comparison image of the written program, including written build expressions and discarded templates. It supports structural inputs whose source typing can fail. Compile this image with `rustc --edition=2024 --crate-type=lib --emit=metadata`. A Rust compiler diagnostic and the Risp preparation verdict are separate observations.

## Portable invocation

```text
risp run FILE NAME [--type GROUND_TYPE]... [--steps N] [VALUE]...
risp emit FILE NAME [--type GROUND_TYPE]... [VALUE]...
```

Each `--type` supplies one explicit type argument in order. Tokens for ground types use the kernel spelling, including compound `Pair` and `Fn` types. All instantiated formal payloads and the result must belong to the portable family. Host arguments use the following transport grammar.

```text
VALUE ::= unit | (boolean B) | (word N) | (symbol S) | (string "text") | (datum D)
        | (pair VALUE VALUE) | (list VALUE...) | (map ((string "key") VALUE)...)
        | (json "encoded JSON text")
D     ::= nil | (bool B) | (num N) | (sym S) | (cons D D)
B     ::= #t | #f
```

`N` is a decimal U32 and `S` is a §2 identifier. The runtime decodes every argument into a fresh owner, including shared actuals. `--steps` requests bounded execution. Interface validation runs before the step budget is applied. On return the runner writes one encoded value and a newline, except that it omits the trailing `unit` for an I/O-capable entry point. Capability is computed conservatively across direct and indirect calls, including branches that may not run. An explicit `print` always writes its line. `emit` with a name and values produces a complete Rust executable for that call. For example, from the repository root:

```sh
target/debug/risp emit lf/return-proof.risp inc '(word 41)' > /tmp/risp-inc.rs
rustc --edition=2024 /tmp/risp-inc.rs -o /tmp/risp-inc
/tmp/risp-inc
```

The output is `(word 42)`. A function receiving a symbol may receive any valid host spelling, including one absent from the source. A pair of separately tagged values and a cons inside a datum have distinct encodings.

## Diagnostics and evidence

`risp check --json FILE` checks source and LF theorems and writes one versioned JSON record to stdout. Success is `{"version":1,"ok":true}` with exit status 0. A rejected source exits 1. Its record has `ok:false`, a stable `code`, a `class`, a human-readable `message`, and a zero-based byte `offset`. When an original source location is available, `file`, `line` and `column` identify it. Lines and Unicode-character columns start at one. Imported definitions use their original file and local offset. Pass `-` for source from stdin.

Use the codes `risp.read`, `risp.front`, `risp.static`, `risp.interface`, `risp.limit`, `risp.host` and `risp.runtime` to classify checker failures. A restricted invocation with `--json` reports its first genuine host denial on stdout with code `risp.permission.denied` and class `PermissionDenied`. A script can recover from a checked operation and exit successfully after this event. Its own diagnostic stream remains stderr. A restricted executable embeds original file locations at build time.

Successful commands exit zero. Preparation and interface errors exit nonzero with the class and a diagnostic on standard error. `ReadError` concerns source bytes, `FrontError` concerns grammar and resolution, `StaticError` concerns typing, loans, staging and LF premises, and `InterfaceError` concerns a host request. Exhausting a resource gives a phase-labelled limit. At a written LF bound, exhaustion of the replay derivation height itself gives `StaticError`. `RuntimeFault` on a validated call indicates an implementation defect.

The Rust reader accepts up to 256 nested lists. Crossing that depth gives `Limit(read)` for source or `Limit(interface)` for a host argument. The generator supports up to 128 stages, 96 active build-time package calls and a work budget of 1,000,000 ticks per module. Exhausting one of these reports `Limit(build)`. LF checking and conversion share a budget of 1,000,000 ticks and a depth limit of 256. A separate `--steps` budget on `run` or `trace` applies to the runtime call after preparation and interface validation succeed.

`risp trace FILE NAME ...` accepts the call arguments of `run` and prints the request, observed accesses and cleanup events, and the encoded return on success. Events refer to a function, activation, source offset, root, field/child path, operation and observed tags. `risp flow-graphs FILE` exports initialization and loan information for Lean graph checking. `risp certificate FILE` emits a Lean typing certificate for the prepared ordinary definitions, including generated helpers. The [verification record](verification.md) describes the coverage of these checks.

The `run` and `trace` commands accept `--trap-int` after the function name to enable cooperative Ctrl-C polling, and `--trap-term` on Linux and macOS to poll for shutdown requests. For I/O-capable calls, `trace` sends its request, events and return record to stderr. Program writes still use their selected streams. An invalid UTF-8 input, file failure or unconfigured signal poll reports `HostError`. [Strings and host I/O](risp-host-io.md)
