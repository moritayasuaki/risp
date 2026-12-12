# Verify risp with risp

From the checkout root, use `risp tasks check`. On a fresh checkout or with
an older installed interpreter, `cargo tasks check` builds the local interpreter
and runs the same [task graph](../../tasks.risp). Neither command requires
Python, a virtual environment or Make.

```sh
cargo tasks build-rust
export PATH="$PWD/target/debug:$PATH"
risp tasks --dry-run check
risp tasks check
```

The release check stops on a missing tool, an unexpected success or rejection,
or a mismatched observation. To rerun one suite, use its task name, for example
`risp tasks verify-streams`. Use `risp tasks check-dev` for the shorter development
loop without Z3. The runner shares prerequisites within a single plan.

## Check a clean checkout

Clone into a new directory to keep previous Cargo and Lake outputs out of
the run. With an installed risp, run the following from the new checkout.

```sh
git status --short
risp tasks --dry-run check
risp tasks check
git status --short
```

The preview lists the commands in execution order. A successful check exits
with status 0 after comparing the stage 2 and 3 compilers. Both Git status
commands should print nothing. To verify tool independence, use a shell
where the [required tools](#tools) are on `PATH` and `python`, `python3`,
`make` and `gmake` cannot be found. Leave the tracked files in place.

On a cold build the runner completes the nine large examples first, then
builds `BackupPolicy`, `LFWriterFactory` and `StdlibMachine` in separate
Lake calls. This keeps those three reductions from competing for memory.
The remaining targets can run in parallel. The runner prints a task's
captured output when it finishes, so a long pause during `proof-examples`
is expected. [Measured clean build](../../spec/verification.md#verification-with-risp-on-12-december-2026)

## Tools

Install Rust with edition 2024 support and Cargo, Lean and Lake as pinned in
[lean-toolchain](../../lean-toolchain), a C11 toolchain, system libcurl and
SQLite, the **Z3 executable**, gzip and base64. The release checks use Unix
process and filesystem features. Editor isolation tests require a host where
the worker can install its own sandbox. `risp tasks setup` builds the Rust
workspace and reports the Rust, Cargo, Lean, Lake, cc and z3 versions.

The default checks work offline after the toolchains are installed.
`risp tasks check-http` additionally uses curl and a temporary loopback
listener. It tests both the HTTP clients and a local package registry.

## What runs

| Task | Evidence |
| --- | --- |
| `test` | Cargo workspace tests, risp suites and native task runner scenarios, including identical source and compiled release plans |
| [`verify-spec`](spec.risp) | Extract the kernel SMT blocks, check 12 obligations and six mutations, then exercise LF edits and replay boundaries |
| [`proof-examples`](examples.risp), `proof-backup`, `proof-writer`, `proof-stdlib`, `proofs` | Build the normalization-heavy examples, `BackupPolicy`, `LFWriterFactory` and `StdlibMachine` sequentially, then the default Lake targets |
| `editor-launch`, `type-soundness`, `string-cases` | Run the Lean comparisons against the checkout interpreter |
| [`audit`](audit.risp) | Import the libraries listed in the Lake configuration and check transitive axiom dependencies in Lean |
| [`verify-native`](native.risp) | Compare source metadata, compiler output, target predictions, actual native returns and deliberately damaged modules |
| [`verify-streams`](streams.risp) | Compare 47 interpreted and compiled executions across 30 programs, including byte streams, file effects, closed stdout and synchronized signals. Check modeled observations and fault injection with Lean |
| [`verify-draft`](draft.risp) | Exercise 191 editor and kernel requests, compose five staged edits and fill the [increment example](../../examples/edit-increment.json) |
| [`verify-models`](models/main.risp) | Compute replay heights, last-use liveness and lookup behavior, compare source-linked Lean and native programs, and check 34 SMT obligations and ten mutation controls |
| [`verify-os`](os/main.risp) | Exercise clients, registry, CLI, retry, filesystem, binary pipes and modeled OS observations |
| [`verify-artifacts`](artifact/README.md) | Reconstruct and validate core, CPS, staging, LF, ownership, trace, execution, I/O and effect-row evidence |
| [`bootstrap`](../tasks/bootstrap.risp) | Rebuild the self-compiling core twice and compare generated Rust, native binaries and program behavior |

## Maintaining the checks

The risp drivers choose the cases, run the tools and check the results.
[host.rs](host.rs) supplies byte-preserving process pipes, invalid UTF-8 argv,
closed output and signal delivery. [probe.rs](os/probe.rs) handles OS fixtures
such as metadata, child lifetimes and the loopback server. These helpers use
Rust facilities outside the current risp subprocess API.

The JSON Lines fixtures are checked in as data and need no generator at run
time. They include cases extracted once from the former Python suites. Keep
the expected values under review when changing the language. Add a row and
update its count assertion when extending a suite.

- [streams.jsonl](streams.jsonl) groups the program, entry, arguments and
  scenarios. Each scenario specifies the input devices and expected final state.
  The interpreter and executable run in separate temporary directories.
- [draft.jsonl](draft.jsonl) records endpoint, arguments, stdin, exit code,
  stdout and the first diagnostic line. The driver resubmits every request.
- [OS observations](os/observations.jsonl) supply modeled inputs and expected
  outcomes. [Artifact fixtures](artifact/README.md) include instructions for
  mutating freshly emitted code.

The original Python programs remain available as historical references outside
the task graph. Coverage concerns the shipped risp, Rust and Lean interfaces.
The standalone Python draft UI and its fallback logic, the Python LF evaluator
and the Python lookup backend are no longer test subjects. The OS tests reuse
the package SHA-256 implementation and query SQLite through risp. These checks
therefore share those implementations with the code under test.
