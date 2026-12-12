# risp tasks

Use the same [dependency planner](plan.risp) and [executor](runner.risp) to build risp itself or a [sample word counter](demo/main.risp). The [workspace](../../tasks.risp) and [demo](tasks.risp) define their tasks in risp. Commands run with **full local access**. Only run trusted projects.

## Develop risp

From the repository root, start with Rust, Cargo and the [native dependencies](../../README.md#build-and-run). The [Cargo alias](../../.cargo/config.toml) builds the checkout's interpreter offline and asks it to run `tasks.risp`. It works on a fresh checkout without Make or an installed risp.

```sh
cargo tasks list
target/debug/risp tasks --dry-run check-dev
target/debug/risp tasks test-risp
target/debug/risp tasks test
```

If you already have a current risp, use `risp tasks` in place of `target/debug/risp tasks`. The CLI passes arguments to the current directory's `tasks.risp`. In this checkout, no arguments lists the targets. A dry run prints the commands in dependency order without executing them. Cargo itself may first build the interpreter when using the alias.

| Task | What runs |
| --- | --- |
| `build-rust` | Build the Rust workspace including `target/debug/risp` |
| `build` | Build the Rust workspace and Lean proofs |
| `test-risp` | Rebuild the workspace and run the risp suites including editor, library, bootstrap and task tests |
| `test-rust` | Run the Rust workspace tests |
| `test` | Run both suites, compile the runner and exercise it end to end |
| `proofs` | Build the large examples, backup, writer and standard library proofs one at a time before the remaining Lake targets |
| `check-dev` | Run `test`, proofs and Lean comparisons for editor launches, core types and strings |
| `setup` | Build the checkout interpreter and probe the release toolchain |
| `check` | Run the full [verification suite](../../tools/verify/README.md), including Z3, Lean, native comparisons and bootstrap |
| `check-http` | Exercise the HTTP clients against a local loopback server |
| `check-editor`, `check-editor-proofs` | Focus on the editor behavior or Restricted Run proofs and comparisons |
| `bootstrap` | [Rebuild the self-compiling core](../../bootstrap/README.md) and compare two generations |
| `task-runner`, `check-task-runner` | Build or test the native runner |
| `task-app`, `editor-app` | Package local macOS applications |

The everyday graph invokes Cargo with `--locked --offline` and uses `target/` in this checkout. An existing Make command like `make check-dev` forwards to the same graph. No task requires Make or Python. The full release check needs the `z3` executable, `gzip` and `base64` on `PATH`. `check-http` is separate so the default checks can run without a listener. Editor isolation tests need a host that permits the editor to initialize its own sandbox.

The workspace timeout is 30 minutes per direct child. Override it with `--timeout-ms`. Use `--events` to get JSON lines. The native runner accepts `target/risp-tasks --workspace test` after `cargo tasks task-runner`. It embeds the graph at compile time. While editing the graph, use `risp tasks` to read the current definitions on every invocation.

## Try the desktop app

On macOS 13 or later with Swift and the macOS SDK installed, run the following commands.

```sh
cargo tasks task-app
open target/risp-tasks.app
```

The **risp** project opens with **build** selected. Review the commands and click **Run task** or choose **test-risp** for a shorter run. Long plans scroll horizontally. To try the demo, switch to **wordcount** in the sidebar.

1. Choose **effects** and click **Run task**. The two steps check the source and show `(print read-file)` for the sample's `main`.
2. Select **run**. Check the five commands in the preview. Keep [notes.txt](demo/notes.txt) or use **Choose…** to select your own UTF-8 text file.
3. Press **⌘R**. Each completed step gets a checkmark. Scroll through **Output** for the test results and the word count. **Reveal executable** selects the built file in Finder.

[SwiftUI](macos/Tasks.swift) handles the window, file selection and display. Opening the window requests a list and a dry run from the bundled runner. Project commands start only when you run a task. The app records the checkout and build tool paths so it can run from Finder. Rebuild it if you move the checkout, change toolchains or edit the runner. Changes to the demo take effect on the next run.

## Run wordcount from the terminal

```sh
cargo tasks task-runner
target/risp-tasks list
target/risp-tasks --dry-run run
target/risp-tasks run
```

The last line should be `lines 4  words 30  bytes 166`. Compare the native program with the interpreter on another file.

```sh
target/wordcount README.md
target/debug/risp examples/task-runner/demo/main.risp README.md
```

The [counter](demo/count.risp) reads a whole UTF-8 file into memory. It counts LF-terminated lines and a final nonempty fragment, splits words on ASCII whitespace, and measures the original bytes.

| Target | Prerequisites | Action |
| --- | --- | --- |
| `check` | None | Type-check the project's `main.risp` |
| `effects` | `check` | Show the inferred effects of `main` |
| `test` | `check` | Run the project's `tests/` suite |
| `build` | `effects`, `test` | Create the output directory and compile `wordcount` |
| `run` | `build` | Run the freshly built binary with one input path |

The planner checks the whole graph before launching anything. It rejects missing or duplicate names, invalid names and cycles. It visits prerequisites in declaration order, so `build` runs the shared `check` once. Each invocation starts fresh. A failed step stops the plan. A failed test leaves the previous binary untouched and skips execution.

```sh
target/risp-tasks --help
target/risp-tasks --out-dir "target/sample output" --input README.md run
target/risp-tasks --timeout-ms 30000 test
target/debug/risp examples/task-runner/main.risp --dry-run build
```

Use `--project DIR` for another project with the same layout and `--risp PROGRAM` to select another risp executable. Paths are relative to the calling directory. The default input is `notes.txt` inside the project. Reserve `OUT_DIR/wordcount` for the build. A successful build replaces that file. Before running the plan, `run` checks that the input does not resolve to the executable. Use separate output directories for simultaneous builds.

## Add a wordcount task

For an interpreted run, insert this pair before the `build` entry in [tasks.risp](tasks.risp). The first list names the task and its prerequisites. The second pair contains an executable and a list of literal arguments.

```lisp
(pair (list String "interpret" "check")
      (pair (string-concat risp "")
            (list String (string-concat source "") (string-concat input ""))))
```

Try it with `target/debug/risp examples/task-runner/main.risp interpret`. Rebuild with `cargo tasks task-runner` or `cargo tasks task-app` to pick up the new task in the compiled versions. Names start with a lowercase ASCII letter and may contain lowercase letters, digits and hyphens. The CLI reserves `list`.

## Check the behavior

```sh
cargo tasks check-task-runner
target/debug/risp effects examples/task-runner/plan.risp plan
target/debug/risp effects examples/task-runner/main.risp main
```

The [workspace tests](../../tools/tasks/tests/workspace.risp) check the development graph. The [planner tests](tests/plan.risp) and [counter tests](demo/tests/count.risp) exercise the pure logic. The [end-to-end scenarios](scenarios.risp) compare interpreted and compiled plans for both projects, simulate missing Cargo, check literal arguments and native output, and verify that invalid plans, missing tools, overlapping paths and failed tests stop execution.

The planner's effect row is `()`. The runner uses directory creation, path checks, process execution and console output. The `effects` task reports the program's row for review. It imposes no sandbox or effect policy. The runner passes arguments directly, closes child stdin and collects UTF-8 stdout and stderr when each command finishes. The default 120-second deadline applies to each direct child. Descendants can outlive a timed-out process. [Process semantics](../../spec/everyday-os.md#read-the-clock-and-bound-child-execution)

For tools consuming the CLI, `--dry-run run` emits one JSON array per step with the task name followed by the executable and its arguments. `--events list` emits each task followed by its direct prerequisites. `--events run` emits `["start",task]`, then `["done",task,stdout,stderr]` or `["failed",task,stdout,stderr]`. Diagnostics also go to stderr. Check the runner's exit status for overall success.
