# risp

risp is a scripting language for people who want to review what AI-generated code will do before they run it. A person or an AI can write the function, and a reviewer can state the behavior it must preserve. The same parenthesized source, with explicit parameter and return types, is readable as text and easy for tools to parse. Run it as a script or compile it to a native executable.

Draft 0.9 supports explicit ownership and borrowing, typed staged generation, and a logical framework (LF) for writing machine-checked proofs. [Kernel specification](spec/risp-kernel-spec.md) · [Command-line reference](spec/risp-command-line.md)

Use the [LF proof library](lf/library/README.md) to prove general theorems with the Risp checker alone. Write statements and tactics as [quoted Risp data](lf/library/README.md#write-proofs-in-risp). The library keeps declarations as syntax trees through imports, tactic expansion and replay. It generates LF text only when passing proofs to the native checker or exporting them for independent checking. [Declare records and inductive types](lf/library/README.md#structures-and-inductive-types), [prove an addition law by induction](lf/library/examples/nat.risp) or [prove that a function with a left inverse is injective](lf/library/examples/left-inverse.risp).

Read [How risp checks a program](spec/type-system.md) for worked examples of copying, moves, loans, effect rows and linear control. Run `lake build TypeSoundness` to check the ordinary core's Lean proofs for typed results and safe resource paths. The guide explains which parts of the runtime have separate proofs.

## Try the desktop editor

If risp is installed with desktop support, run `risp edit`. To try the latest editor from a checkout, install FLTK 1.4+ (`brew install fltk` on macOS), Rust with Cargo, and a C++17 compiler. On a Mac, `cargo tasks editor-app` creates a local `target/risp.app` you can double-click. On macOS or Linux, launch directly from the repository root with this command.

```sh
cargo run --locked --offline -p risp-interpreter --features desktop-editor -- edit
```

The **Definitions** pane opens with the function below and a call to `(hello)`. Click **Run** (⌘R on Mac, Ctrl+R on Linux) to print the greeting. In **Interactions**, enter `:effects (hello)` to see `(print)`.

```lisp
(def hello () () Unit
  (print "Hello, world!"))
```

In **Source**, click ▾ beside line 2 to fold just the `print` call. Switch to **Blocks** above the code. The same call stays folded. Click ▸ on its summary to open it, double-click the greeting, type `Hello from risp!` and press Enter.

Press ↑ to select the call and Space to fold it. Back in **Source**, click `(print …)` to reveal the greeting. **Run** prints your edit even before you save.

Use **★ Mark** to highlight expressions you care about, then **Focus** to fold unrelated branches. **Show all** brings everything back and keeps your marks. [Edit and focus in Source, Blocks, Indent, Math and Diagram](spec/tooling.md#edit-expressions-in-definitions)

The inspector shows effects, imports and signatures alongside your edits. **Check** refreshes it immediately. Press **F12** on the call to `hello` to jump to its definition, **Navigate → Back** to return or **Shift+F1** for an explanation. Open [generated-inc.risp](examples/generated-inc.risp) and choose **View → Staged code** to compare the generated packages with the residual definitions. [Editor walkthrough](spec/tooling.md#use-the-graphical-editor)

**Run** starts an OS-sandboxed session with console I/O, embedded standard modules, a 5-second CPU budget and a 256 MiB memory budget. The inspector uses its own restricted worker. If the OS cannot apply the restrictions, the worker stops. [Platform support and limits](spec/tooling.md#restricted-workers)

Use **Run → Run with Full Access…** only for trusted code that needs other resources. The confirmation covers that session and its interactions. The next ordinary Run is restricted again. [Access rules and save conflicts](spec/tooling.md#review-and-run-a-draft) · [Executable behavior scenarios](interpreter/editor/workspace.feature)

Run `cargo tasks check-editor-proofs` for the Lean proofs, axiom audit and checks against the actual controller and worker policies. Run `cargo tasks check-editor` for the native behavior tests without opening a window. [What the proofs guarantee](spec/verification.md#restricted-run) · [How to add a scenario](spec/tooling.md#develop-the-editor-with-bdd)

Run `cargo run --quiet --offline -p risp-interpreter -- run examples/hello-world.risp hello` to print the greeting directly. The runtime also supports stderr, line input, UTF-8 files and cooperative interrupt and shutdown handling. For monomorphic higher-order I/O programs, Lean checks the emitted Rust and proves that the interpreter and compiled target issue the same ordered requests. Inferred effect rows can depend on callback parameters. For a factory, `risp effects FILE NAME` reports the effects of obtaining the callback, and `--stage 1` reports the effects of invoking it. A returned lambda can keep an immutable argument such as the caller’s file path. [Strings and host I/O](spec/risp-host-io.md)

## Choose how a request is handled

The [handler example](examples/handlers.risp) defines a `Log` effect. The same `greet` function can print a message, write it to a captured path or stay quiet. Each handler must resume exactly once on normal completion.

```sh
risp effects examples/handlers.risp greet     # (Log)
risp effects examples/handlers.risp console   # (print)
risp run examples/handlers.risp console       # Hello, world!
```

Try [passing a callback through a request](examples/handler-callbacks.risp) and [doing work after resumption](examples/resume.risp). The first example builds a logger without printing until you invoke it. The second replies to two requests, prints `body`, then finishes the clauses in reverse order and returns `42`.

```sh
risp effects examples/handler-callbacks.risp logger            # ()
risp effects examples/handler-callbacks.risp logger --stage 1  # (print)
risp examples/handler-callbacks.risp                           # info: ready
risp examples/resume.risp
```

The [nested example](examples/handler-nested.risp) forwards a request to an outer logger. The [recursive example](examples/handler-recursive.risp) shows why three requests made in descending order finish in ascending order. Lean checks both translations. Try [branching recursion](examples/handler-tree.risp) and [mutual recursion](examples/handler-mutual.risp) to [trace how calls resume](tools/verify/artifact/README.md#trace-general-recursion), including what happens if a file write fails.

[Follow a callback through recursive calls](tools/verify/artifact/README.md#trace-higher-order-recursion). A pair of functions passes a writer back and forth. Lean checks that the file receives the input text and that a partial write skips pending logs in the example trace.

The checker also handles [generic recursion](examples/handler-generic.risp) and [multiple clauses in one handler](examples/handler-multi.risp). [Try a callback pipeline](examples/README.md#pass-callbacks-through-a-handler) that builds a new function at each step.

[Prove termination for every input line](tools/verify/artifact/README.md#input-dependent-recursion). The [suffix printer](examples/handler-line-tail.risp) resumes once per Unicode scalar. Lean infers that the remaining text gets shorter and proves that no fixed call depth covers all possible lines. [Try passing the shorter string through a callback](tools/verify/artifact/README.md#shortening-a-string-through-a-callback), including a closure that captures a file path.

[Try a two-argument termination proof](tools/verify/artifact/README.md#lexicographic-recursion). When the inner string runs out, the worker shortens the outer one and reads a new line of any length. Lean infers which argument to compare first across the callback and proves that both executions agree for every input.

When the callback swaps the arguments, [size-change termination](tools/verify/artifact/README.md#size-change-termination) can still prove progress. In [this example](examples/handler-sct.risp) either position can grow on one call, but two trips through the callback shorten both strings. [Compare two paired-lamp examples](tools/verify/artifact/README.md#dynamic-variable-reordering) to see how the checker reorders binary decision diagrams to keep related choices together. [Try exact ordering](tools/verify/artifact/README.md#optimal-variable-ordering) on the swapping callback to see why nine shared decisions suffice.

[Prove termination without choosing a call depth](tools/verify/artifact/README.md#check-a-termination-bound). Give the [recursive copier](examples/handler-descent.risp) a count of 300 and Lean checks all 300 steps for every possible sequence of input lines. The same check covers [retries on empty input](examples/handler-inputs.risp) and arbitrary file contents. See how [remembering a string comparison](tools/verify/artifact/README.md#string-comparisons) or [solving a repeated string equation](tools/verify/artifact/README.md#repeated-strings-and-concatenation) proves that a function can recurse only once. The [string solver](spec/verification.md#deciding-string-equations) decides complete path conditions, including [a match beyond the old split limit](tools/verify/artifact/README.md#complete-string-decision).

[Handler guide](spec/risp-host-io.md#custom-effect-handlers) · [Proof coverage](spec/verification.md#user-defined-effect-handlers) · [Translation checker](tools/verify/artifact/README.md#handler-translation-validation)

## Review a generated function

Suppose an AI changes `writer`, a function that accepts a path and returns a callback. A reviewer wants to know when the file can change and what will be written there. From the checkout, run these checks before executing the function.

```sh
risp check --json examples/factory-io.risp
risp effects examples/factory-io.risp writer             # (eprint)
risp effects examples/factory-io.risp writer --stage 1   # (write-file)
RISP=risp risp lf/contracts/writer-factory.risp         # Proved (writer-logs-then-writes)
```

The first effect row describes creating the callback. The second describes invoking it. The LF contract also checks **whose path and whose text** the callback uses. Swapping the arguments in `(write-file path text)` leaves both rows unchanged and makes the proof fail. The contract stages its theorem and calls the native checker. To check another revision, pass its path after the contract, as in `RISP=risp risp lf/contracts/writer-factory.risp --json examples/factory-io.risp`. The `RISP` setting selects the installed interpreter for staging and checking. [Writer source](examples/factory-io.risp) · [Contract](lf/contracts/writer-factory.risp)

For your own writer, specify the expected destination and contents with `WritesFile`. Both can use arguments, string literals and concatenation. The same `by-write` rule checks direct writes and writes made by a returned callback. Run `RISP=risp risp lf/contracts/file-write.risp` to try both. [Worked contracts](lf/contracts/file-write.risp) · [Syntax and scope](spec/risp-kernel-spec.md#specify-the-destination-and-contents-of-a-write)

Open `risp edit examples/factory-io.risp` in the desktop editor. Click **Run** to load the definitions, then enter `:effects (writer "notes.txt")` in **Interactions** to inspect creation without touching the file. For example-based tests, write test functions in risp and run `risp test`. The separate experimental structured editor can also show what type or proof belongs at an unfinished expression and which names are in scope there. [Desktop walkthrough](spec/tooling.md#use-the-graphical-editor) · [Script tests](spec/script-tests.md) · [Structured editing](draft/README.md#opening-a-draft)

For a function that must pass control onward exactly once when it returns normally, use a `Cont` parameter. A tail call such as `(invoke f k)` can transfer the same continuation to a reader chosen at runtime. Lean proves that the interpreter and compiled model agree on which continuation resumes, what it receives, and what I/O happens before and after. [Try the forwarding example](examples/README.md#forward-a-continuation-to-a-selected-reader) · [Proofs and scope](spec/verification.md#linear-cps-control)

A relay can be generic over both the value it delivers and the answer its callback returns. The same definition can pass a string to a file writer that returns a count, then pass that count to a callback that returns a status string. [Try the polymorphic relay](examples/README.md#use-one-relay-with-two-answer-types)

## Check a generator before it runs

Typed staging lets a risp program build a specialized function from a template. `risp analyze` checks types and ownership in every written template, including ones in branches the generator never selects. In the increment example, the generator supplies the constant `1` at build time and leaves `x` as a runtime argument. You can read the generated risp and check its LF theorem that `inc(41) = 42`. [Generator and theorem](examples/generated-inc.risp) · [Generated risp](examples/generated-inc.residual.risp)

```sh
risp analyze examples/generated-inc.risp
risp residual examples/generated-inc.risp
risp check examples/generated-inc.risp
```

The CLI and desktop editor use [CMTT preparation](stdlib/cmtt/README.md#direct-cli-and-desktop-preparation) for both staged and contextual code. The editor shows the same generated names and call sites that the checker used. The linked increment example retains the original helper names used by its proof.

From the checkout, use the [CMTT front end](stdlib/cmtt/README.md#cli-compiler-and-editor) for both `staged` and `contextual` programs. It runs on an existing interpreter. The last command asks the editor to find the definition referenced in the LF theorem.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" tasks cmtt check examples/generated-inc.risp
"$RISP" tasks cmtt run examples/generated-inc.risp inc '(word 41)'
"$RISP" tasks cmtt editor definition examples/generated-inc.risp 146
```

## Everyday scripts

To run a script with access to selected files, use `risp restricted`. Run the [staged contracts](lf/contracts) as Risp scripts. For a contract already in plain LF, use `risp prove PROGRAM CONTRACT.lf`. The walkthrough includes a CSV conversion, a denied write, and a theorem covering every 32-bit input. [Restricted scripts and function proofs](spec/restricted-scripts.md)

A script starts at `main` and receives ordinary command-line strings. This example reads stdin, writes lines containing `ERROR` to stdout, and prints their count to stderr.

```sh
cargo build --locked --offline -p risp-interpreter
printf '%s\n' 'ready' 'ERROR disk full' | target/debug/risp examples/log-filter.risp
target/debug/risp effects examples/log-filter.risp main
```

The two streams contain `ERROR disk full` and `1`, respectively. The inferred effect row is `(print eprint next-line)`. For a file-processing example, run `target/debug/risp examples/csv-to-json.risp input.csv output.json`. It imports two standard modules and preserves quoted and multiline CSV fields. [Script reference](spec/scripting.md) · [Worked examples](examples/README.md)

To back up a tree of log files, run `target/debug/risp examples/backup-files.risp 'logs/**/*.log' backup`. Risp can also rename files or directory trees and remove files or empty directories. [Backup example](examples/backup-files.risp) · [Filesystem operations](spec/risp-host-io.md#filesystem-behavior)

Try the [task runner and builder](examples/task-runner/README.md) with `cargo tasks task-runner` and `target/risp-tasks run`. Risp plans the dependencies, checks the source, shows effects, runs tests and builds a native word counter. On macOS, `cargo tasks task-app` builds a desktop window for both risp development and the word counter. Tasks run with full local access.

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

Start in the checkout root. `cargo tasks` builds the local interpreter and runs [tasks.risp](tasks.risp). This works without Make or an installed copy of risp. A current `risp` on your path also accepts `risp tasks` directly.

```sh
cargo tasks list
target/debug/risp tasks --dry-run test
target/debug/risp tasks check-dev
target/debug/risp run ownership/last-use.risp last-use
target/debug/risp run lf/return-proof.risp inc '(word 41)'
```

The last two calls print `(word 3)` and `(word 42)`. Running `target/debug/risp check ownership/write-before-read.risp` exits with `StaticError` because the later read keeps the shared borrow live across the write.

Use `risp tasks build` for the Rust workspace and Lean proofs, `risp tasks test` for the Rust and risp suites, or `risp tasks test-risp` for a shorter loop. `check-dev` combines the tests, native runner scenarios, proofs and Lean comparisons. [Task guide](examples/task-runner/README.md#develop-risp) · [Build definitions](tasks.risp)

### Run the full check from a fresh clone

Install the [release tools](tools/verify/README.md#tools), including the Z3 executable, gzip and base64. The verification drivers run in risp without Python or Make.

```sh
git clone https://github.com/moritayasuaki/risp.git
cd risp
cargo tasks check
```

If you already have a current risp, use `risp tasks check` in place of the last command. Both commands build the checkout, run the tests, check the proofs and compare two generations of the self-hosted compiler. The first run can spend several minutes on the Lean examples. The runner builds the largest proofs one at a time to limit memory use. [Verification guide](tools/verify/README.md) · [Clean build measurements](spec/verification.md#verification-with-risp-on-12-december-2026)

The [worked examples](examples/README.md) take a function from an editor hole to an interpreted result and a verified Safe Rust translation.

## Bootstrap risp with risp

Run `cargo tasks bootstrap` to build the core compiler written in risp. It compiles its own source twice. The build checks that the two generations produce byte-identical Rust source and native executables, then compares programs built by the final compiler with the interpreter. The resulting compiler is `target/bootstrap/stage3/rispc`. [Bootstrap guide and hello world example](bootstrap/README.md)

## Specifications and implementations

| Component | Specification | Implementation |
|---|---|---|
| Reader, core and ownership | [Kernel §§1–7, 10–11](spec/risp-kernel-spec.md) | [Kernel crate](kernel/src/lib.rs), [flow analysis](kernel/src/flow.rs), [runtime machine](kernel/src/runtime.rs) |
| Staging and proofs | [Kernel §§13–18 and 23](spec/risp-kernel-spec.md), [canonical replay height](risp-replay-fuel.md) | [CMTT preparation](interpreter/cmtt/bridge.risp), [kernel adapter](interpreter/src/stage.rs), [LF checker](interpreter/src/lf.rs) |
| Interpreter and host calls | [Interpreter §§19–20](spec/risp-interpreter-spec.md) | [Preparation and invocation API](interpreter/src/lib.rs), [portable values](interpreter/src/host.rs) |
| Compiler | [Compiler §§8–9](spec/risp-compiler-spec.md) | [Rust emitter](compiler/src/lib.rs), [verified translations and native checks](compiler/README.md) |
| Editor | [Desktop walkthrough](spec/tooling.md#use-the-graphical-editor), [structural editing](spec/risp-editor-spec.md), [snapshot format](spec/risp-draft-interchange.md) | [Desktop editor in risp](interpreter/editor/editor.risp), [headless editor commands](draft/README.md) |
| Standard library | [Library §24](spec/risp-standard-library-spec.md) | [Ordinary Risp definitions](stdlib/core.risp), [All-input machine contracts](stdlib/SpineMachine.lean) |
| Typed lookup extension | [Module and variant profile](lookup/risp-typed-lookup-spec.md) | [Lookup crate and examples](lookup/README.md) |

Ordinary scripts can import the standard definitions with `(import "std/core")`. A staged module can include them once in its `base`. The typed lookup extension has its own executable and profile.

## Verification

`cargo test --locked --offline --workspace` exercises the Rust implementation. `lake build` elaborates the Lean libraries and builds the proof tools. `cargo tasks check` also exercises the executable examples, Z3 obligations and negative controls, editor integration, Lean certificates, damaged traces, and compiled native calls. See the [verification record](spec/verification.md) for the commands, versions and scope of the results.

The reader accepts UTF-8 inside string literals and ASCII elsewhere. Punctuation such as `?` and `!` is valid in strings and comments and rejected in identifier spellings, including quoted symbols. Editor holes live in revisioned trees. Staging checks unselected written branches and preserves the public map through generation. Proof replay measures derivation height, and a bounded host invocation counts runtime steps through cleanup. These distinctions are part of the published Draft 0.9 semantics.
