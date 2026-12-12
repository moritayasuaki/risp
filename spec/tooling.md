# Interactive evaluation and packages

## Use the graphical editor

Open a Terminal and run `risp edit`, or open an existing file with `risp edit examples/hello-world.risp`. The executable includes the Risp editor program. Risp evaluates its actions and performs document I/O. The native host supplies the widgets, file dialogs, atomic save, and pipes to a separate Risp session. [Editor program](../interpreter/editor/editor.risp) · [Risp tests](../interpreter/editor/tests/controller.risp)

To try the desktop version on a Mac with Rust, Cargo, a C++17 compiler and Homebrew, run these commands in Terminal. If you already have the checkout, start in its root and use the last command. Install FLTK first if it is missing.

```sh
brew install fltk
git clone https://github.com/moritayasuaki/risp.git
cd risp
cargo run --locked --offline -p risp-interpreter --features desktop-editor -- edit
```

For a double-clickable macOS build, run `cargo tasks editor-app` and open `target/risp.app`. This builds a local development bundle. It leaves any installed CLI and file associations alone. Rebuild the bundle and reopen it after editing its source.

On Linux, install the FLTK 1.4+ development libraries, including `fltk-config`, and run the same Cargo command from the checkout. To install or update the `risp` command on your path, run `cargo install --locked --offline --path interpreter --features desktop-editor --force` in the repository root.

### Review and run a draft

1. Start with `risp edit`. The **Definitions** pane contains a function named `hello` and a call to it. The **Effects and imports** inspector shows the result type `Unit` and effect row `(print)` automatically. Press **Check** (⌘⇧K on macOS, Ctrl+Shift+K on Linux) to return to that view at any time. Click **Run** to see `Hello, world!` in **Interactions**.
2. Type `(hello)` in the input at the bottom and press Return to call the same function. Try `:effects (hello)` to see `(print)`. Shift+Return inserts a new line.
3. Change the greeting in **Definitions** and press ⌘R on Mac or Ctrl+R on Linux. Run starts a fresh session from the current text, including unsaved edits. Use **Save** to keep your changes in a UTF-8 file.

The inspector uses a private snapshot of **Definitions**. Editing cancels the current inspection and clears its result immediately. The selected view refreshes after a 250 ms pause. Use × to hide the pane and stop automatic checks for this document. **Check** or **View** brings it back. Changing the draft leaves the transcript, input and running session intact. Interactions uses the snapshot from the last Run.

**Whole program** combines possible host operations across the linked definitions, including unused helpers, embedded modules, returned callbacks and top-level expressions. A callback parameter can introduce additional effects. Each function's own row shows these as variables such as `(row 0)`. **Top-level only** lists requests from evaluating the written expressions and bindings. A file containing only definitions can have an empty top-level row even when its `main` writes files. Checking prepares generators and replays embedded LF declarations but never invokes the top-level expressions. A failed check suppresses the summary.

To try the writer example, use **Open** to select `examples/factory-io.risp`, then click **Check**. Under `writer`, `Effects (eprint)` applies to creating the closure. `Stage 1 (write-file)` applies to invoking it. Effect rows describe potential requests, including requests the host would deny. Click **Run**. Enter `:type (writer "notes.txt")` to see `(Fn (String) Unit)` and `:effects (writer "notes.txt")` to see `(eprint)`. Both inspections leave the file untouched. To check what the returned callback writes, run `./target/debug/risp prove examples/factory-io.risp lf/writer-factory.lf` in Terminal from the checkout. It prints `Proved (writer-logs-then-writes)`. [Writer source](../examples/factory-io.risp) · [LF contract](../lf/writer-factory.lf)

Run checks the module declarations together, then evaluates top-level expressions in order. When you open a script that only defines functions, invoke the one you want in Interactions, such as `(hello)` or `(main)`. The badge next to Interactions shows the current access level.

| Action | What is allowed |
| --- | --- |
| **Check** and background inspection | Embedded `std/` imports. A local or package import produces a diagnostic. No interactive input, program file writes or top-level calls. |
| **Run**, ⌘R, Ctrl+R or F5 | A fresh **Restricted** session with console input and output, including byte streams, and embedded `std/` imports. Host calls to files, the environment, processes, HTTP and SQLite are blocked. |
| **Run → Run with Full Access…** | After confirmation, the program, its imports and all Interactions for this session have the ordinary CLI host's access. Relative file operations use the document's directory. An untitled document uses the launch directory. |

The full-access dialog defaults to Cancel, which keeps the current session. Approval lasts through `:reset` in that session. Stop, a successful Open, New or a fresh Run ends the previous session. Each full-access launch requires its own confirmation. Full Access and the standalone `risp repl` and script commands retain their ordinary host access without the editor's worker limits. Background inspection stays restricted even during Full Access.

**Save** compares the opened file and its original contents again before replacing it. If the file has changed, disappeared or been replaced, the draft stays open. Use **Save As** with a different name to retain both versions. The editor stages writes in the destination directory and preserves ordinary Unix permission bits. Existing symbolic links are resolved on open. A concurrent modification in the narrow interval between the final check and rename can still race the save.

To use the greeting as a command-line script, replace the final top-level `(hello)` with `(def main () () Unit (hello))`, save it as `greeting.risp`, and run `risp greeting.risp` in Terminal. You can also call `(main)` in Interactions after clicking **Run**.

When a program calls `(read-line)`, type the input text in the same box and press Return. **Run → Send End of Input** closes the input stream. **Stop** ends the running session, including a program waiting for input. Press **Run** to start again.

To explore the editor itself, open `risp edit interpreter/editor/editor.risp` from the checkout and click **Run**. Enter `(editor-action "run" #f #t #t)` in Interactions to see the three requests issued by Run during an active session: stop the old session, clear the transcript, and start a new one. Enter `:effects (editor-read "lesson.risp")` to inspect the file-read effect. After editing the controller, use `risp test interpreter/editor/tests` to check your changes. Rebuild the executable to use them in the installed editor.

### Inspect source and navigate

Use **View** or the dropdown at the top of the inspector. Edit the original S-expressions in **Definitions**. Each projection is read-only and leaves spelling, comments, selection and undo history in the source intact.

| View | What to look for |
| --- | --- |
| Effects and imports | Whole-program and immediate rows, public signatures, callback rows and expression line numbers |
| Dependencies | Declared imports, selected names and aliases. Embedded modules are followed transitively. Local and package imports are marked blocked and never opened. A parseable draft retains this list even when type checking fails. |
| Staged code | Open [generated-inc.risp](../examples/generated-inc.risp). Follow `inc` to the generated template and its lifted constant, then compare with the residual definitions. Each stage shows its actual reachable code packages. |
| DOM tree and Blocks | Inspect atoms, strings and list boundaries as a labelled tree or nested outlines. |
| Ellipsis and Indentation | Move the caret to expand its path through the draft, or read the whole hierarchy with ▾ and indentation in place of list parentheses. |
| Math and Category diagram | Read signatures and common operations as Unicode formulas, or trace applications as arrows and products. These are syntax views. They make no claim of mathematical equivalence. |
| Card hands | Read each list as a numbered hand. ♠ marks the head, ♦ an atom, ♥ a string and ♣ a link to another hand. |

Use **Navigate → Go to definition** (F12) on `hello` in the starter call. **Explain symbol** (Shift+F1) shows the signature or a built-in explanation such as where `print` sends text. **Back** (⌘[ or Ctrl+[) returns to the previous location and view. Navigation understands lexical scope in the current draft. An explicit import leads to its local import declaration. For embedded standard modules, the inspector also shows the exported definition, including behind an alias. An import of all exports selects the embedded module path. Editing clears the location history so that old offsets cannot point into new text.

### Restricted workers

Ordinary Run, Check and each inspection use fresh worker processes. Run shares its budget with subsequent Interactions, including after `:reset`. Waiting for input consumes no guest CPU time. Stop is always available for a running session. The editor clears the child's environment, reads at most 8 MiB of source plus one overflow byte, closes the private snapshot and extra descriptors, and applies the OS policy **before parsing**. It also limits risp host calls to console I/O and module loading to embedded standard modules. Inspector workers have no interactive input.

| Platform | OS boundary and resource limits |
| --- | --- |
| macOS | A deny-by-default Seatbelt profile, a 5-second [CPU limit](https://developer.apple.com/library/archive/documentation/System/Conceptual/ManPages_iPhoneOS/man2/setrlimit.2.html) and a 256 MiB cap on live Rust allocations. A watchdog also checks the process's physical footprint every 10 ms. Native allocations can briefly exceed the budget between samples. |
| 64-bit x86 or Arm Linux | Requires [close_range](https://man7.org/linux/man-pages/man2/close_range.2.html), no-new-privileges and [seccomp filters](https://docs.kernel.org/userspace-api/seccomp_filter.html). The filter allows standard-stream I/O in the correct direction and selected runtime calls. [Process limits](https://man7.org/linux/man-pages/man2/getrlimit.2.html) set a 256 MiB address-space ceiling and a CPU signal at 5 seconds with a hard stop at 6 seconds. |

If setup fails, including inside an incompatible outer sandbox, the worker stops before processing the draft. It never retries with Full Access. A limit stops that worker and reports the reason. Start another Run for a fresh budget. Syntax projections accept up to 1 MiB of source. The inspector and transcript each keep at most 256 KiB of text. These limits concern editor workers. The native UI, file picker, document saves and any explicitly approved Full Access session are outside the worker sandbox.

### Check the Restricted Run proofs

Run `cargo tasks check-editor-proofs` from the checkout with Lean, Lake and Rust installed. It checks the session invariants, compares the Linux filters with their Lean instruction images, tests resource boundaries and runs the real controller for all 72 combinations covered by the launch and completion cases. It requires no display or special OS privileges. The separate `cargo tasks check-editor` scenarios exercise the operating system and need a host that permits installing the worker sandbox.

The [proof scope and assumptions](verification.md#restricted-run) distinguish requested effects from performed effects, and the worker's accounting from real process measurements. In particular a passing native memory sample cannot exclude a brief spike between checks.

### Develop the editor with BDD

Use behavior-driven development for changes to the desktop. Start with what a user should observe.

```gherkin
Scenario: Decline a request for full access
  Given a restricted session with a greeting and pending input
  When I decline Run with Full Access
  Then the original session and my input are intact
  And the file is untouched
```

1. Add a scenario to [workspace.feature](../interpreter/editor/workspace.feature). The [headless test](../interpreter/tests/editor_behavior.rs) reads it directly and fails on unknown steps. Use one blank line between scenarios. Add a step definition when a new behavior needs one.
2. Run `cargo tasks check-editor`. Verify the scenario fails for the intended reason. The runner uses the actual risp controller, document operations and child processes with simulated widget events and dialog responses.
3. For action ordering, add a [Given/When/Then test in risp](../interpreter/editor/tests/behavior.risp) and change the [controller](../interpreter/editor/editor.risp). Use `target/debug/risp test interpreter/editor/tests` for quick feedback. Native tests exercise [save conflicts](../interpreter/tests/editor_document.rs), [review diagnostics](../interpreter/tests/editor_review.rs), [access restrictions](../interpreter/tests/editor_repl.rs) and [session cleanup](../interpreter/tests/editor_session.rs).
4. Run [macOS](../interpreter/tests/editor_isolation.rs) and [Linux](../interpreter/tests/editor_linux.rs) isolation scenarios on their respective hosts. These probe OS operations directly, including file access, socket creation and process launch. Both Linux filters also have host-independent instruction tests. The workspace scenarios exercise CPU and memory exhaustion from risp followed by a successful new Run.
5. Run `cargo tasks check-editor` again and refactor while it stays green. Finish with `cargo tasks check-dev`. For widget changes, open the desktop build and try the same workflow with mouse and keyboard. The headless tests do not exercise the toolkit's rendering.

## Try code in the REPL

Run `risp repl` from the directory containing your script. Enter an expression and press Return. The interpreter waits for the rest of an open list or quoted string. A semicolon starts a comment through the end of the physical line. A physical newline inside a REPL string becomes a newline in its value. In a script file, write that newline as `\n`.

```text
risp> (print "Hello, world!")
Hello, world!
risp> (def twice () ((n U32)) U32 (add n n))
risp> (let count U32 (twice 3))
risp> (add count 1)
(word 7)
risp> :type (pair count "items")
(Pair U32 String)
risp> :effects (print "example")
(print)
```

Bare expressions use the script interpreter, including its file and stream primitives. For example, `(read-line)` consumes the next line of standard input. A non-Unit result appears in the CLI's portable value syntax. A function value displays its type. Unit expressions such as `print` simply perform their effects.

A session retains `def`, `view` and `import` declarations. A top-level `(let NAME EXPR)` evaluates its initializer once, infers its type and retains the resulting portable value. Supply `(let NAME TYPE EXPR)` to check a type annotation. Each new expression receives a fresh copy of these session values. Define functions with explicit parameters for values they need. Re-enter a binding or declaration to replace it. A failed type check leaves the previous definition available. A runtime error returns to the prompt and preserves host effects that completed before the error.

Use `:type EXPR` to check the result type and `:effects EXPR` to inspect the effects of evaluating that expression. Both commands only check the expression. `:help` lists the commands, `:reset` clears the session, and `:quit` or EOF exits. Piped sessions omit prompts. Diagnostics go to standard error. EOF inside an unfinished form produces an error exit.

## Create and share a library

These commands create a library and a separate application in an empty directory. They assume the `risp` executable is on your path.

```sh
mkdir greeting app
(cd greeting && risp pkg init greeting 1.0.0)
cat > greeting/src/lib.risp <<'RISP'
(export greet)
(def greet () ((name String)) Unit
  (print (string-concat "Hello, " (string-concat name "!"))))
RISP
(cd greeting && risp pkg pack)
(cd app && risp pkg init example && risp pkg add ../greeting/greeting-1.0.0.rpk)
cat > app/main.risp <<'RISP'
(import "pkg/greeting" greet)
(def main () ((name String)) Unit (greet name))
RISP
risp app/main.risp world
```

The last command prints `Hello, world!`. You can hand the single `greeting-1.0.0.rpk` file to another project. It includes the library's sources and all its locked transitive dependencies. For local development, run `risp pkg add ../greeting` in the application to depend on the working directory.

| Command | Behavior |
| --- | --- |
| `risp pkg init NAME [VERSION]` | Creates a project in the current directory. The default version is `0.1.0`. Existing `src/lib.risp` source is preserved. |
| `risp pkg add DIRECTORY_OR_RPK` | Adds or replaces a direct dependency using its declared name and exact version. The argument resolves from the current directory. Unrelated packages keep their snapshots, even if their original sources have moved. |
| `risp pkg list` | Lists the installed versions and marks transitive dependencies. |
| `risp pkg sync` | Refreshes the lock by reading the manifest's authoring locations. For a directory dependency this follows the dependency manifests recursively. A missing location or conflicting version fails the refresh. |
| `risp pkg pack [OUTPUT.rpk]` | Packages the project's current `src/**/*.risp` files and locked dependencies. The default output in the current directory is `NAME-VERSION.rpk`. |

## Imports and reproducibility

The nearest enclosing `risp.pkg` determines the project for an entry script, starting in the script's directory. Standard input and the REPL start in the working directory. Project commands other than `init` also find the enclosing project from a subdirectory.

- `(import "pkg/greeting" greet)` selects an export from `src/lib.risp`.
- `(import "pkg/greeting/text/format.risp" (format-name as label))` selects an export from another source module in that package.
- Within a package, `(import "helpers.risp")` resolves from the importing module. A relative import must stay inside the package's `src` tree. Package sources must be regular UTF-8 files. Symbolic links in the source tree are rejected.
- Each library can import its declared direct dependencies. The application must declare a package itself to import from it directly. File-relative imports in ordinary scripts and embedded `std/...` modules continue to work. If no package resolves a `pkg/...` import, an existing ordinary file at that relative path is still usable. Use `./pkg/...` to select the relative path explicitly.

Commit both `risp.pkg` and `risp.lock` when sharing an application. The manifest records each dependency's authoring location. For example, `(dependency "greeting" "1.0.0" "../greeting")` follows `(package "example" "0.1.0")`. The lock contains the actual module text for every installed dependency. New locks also record a fingerprint of the manifest, including its release pins. Existing version 1 lockfiles remain readable. Checking, running, emitting and packing use that snapshot, even after its authoring directories or archives have moved. Refresh it with `pkg sync` when intentionally pulling in directory edits. To run the emitted standalone executable, build the output of `risp emit-script app/main.risp` with Rust as usual.

Names start with a lowercase ASCII letter and consist of lowercase ASCII letters, digits and hyphens. Versions are exact `MAJOR.MINOR.PATCH` triples. A dependency graph can contain one version and one set of source contents per name. Resolution checks duplicate and missing modules, version conflicts and dependency cycles. Locks and archives use a deterministic, versioned S-expression encoding with sorted package and module records. Installing an archive reads its data without extracting files or running package hooks.

Package commands serialize updates to a project and replace each completed file by rename. During an add, the new snapshot is staged before the manifest changes. Readers can use that snapshot if the writer is interrupted between renames. If a writer was forcibly terminated, confirm it has exited before removing a leftover empty `.risp-pkg-writing` directory. A subsequent `pkg add` completes the pending install before staging another one, and `pkg sync` can refresh the lock from the manifest locations.

## Discover and publish packages

`risp pkg search [TEXT]` searches package names and descriptions. The built-in catalog works offline and includes `text-lines` and `retry`. Inside a project, `risp pkg add text-lines` selects its newest numbered release. Use `risp pkg add text-lines@1.0.0` to select an exact version. Both forms pin the exact release and its SHA-256 digest. A directory or archive path still works with `pkg add`. [Bundled packages](../registry/README.md)

```sh
risp pkg search lines
mkdir my-app
cd my-app
risp pkg init my-app
risp pkg add text-lines@1.0.0
```

An ordinary module can now use `(import "pkg/text-lines" join-lines)`. Calling `(join-lines (list String "first" "second"))` produces a string with one LF between the words.

A registry can also be a directory or an HTTP(S) URL. Select it with `--registry LOCATION` or the `RISP_REGISTRY` environment variable. The command-line option takes precedence. Run the publication command from the library project and the install command from the consuming project.

```sh
risp pkg publish "A short description for search" --registry ../catalog
risp pkg search --registry ../catalog
risp pkg add greeting@1.0.0 --registry ../catalog
```

Publication writes an archive and atomically updates `index.risp`. A version's archive contents are immutable. If a publisher exits before updating the index, repeating the same publication reuses the existing archive. Once the old publisher has exited, remove its leftover empty `.risp-registry-writing` directory before retrying. Serve that directory with an ordinary static HTTP server to let other machines search and install from its URL. No account or server-side package code is required. The repository also ships the files for its built-in catalog. [Registry index](../registry/index.risp)

Clients verify the downloaded archive against the index before updating the project. A subsequent `pkg sync` checks the digest saved in the manifest. Registries supplied by filesystem path can move with the project when their relative layout stays the same. A failed refresh leaves the previous lock usable. A lock includes the exact source snapshot, so running or compiling an installed project works offline.

## Build an executable to share

```sh
risp build examples/record-note.risp -o record-note
./record-note notes.sqlite "Today's note"
```

`risp build FILE [-o EXECUTABLE]` invokes rustc on the development machine and includes the project's installed packages. Copy the resulting executable to a compatible OS and CPU. It runs independently of the source tree, lock, Rust toolchain and Risp installation. Programs using the HTTP or SQLite modules use native platform libraries. They can run with an empty executable search path. A plain script has no Risp service-library link requirement.

The development machine needs a Rust toolchain with edition 2024 support and linkable libcurl and SQLite libraries for service builds. The default service build links those two platform libraries. The receiving system must provide compatible runtime libraries, including SQLite with `sqlite3_total_changes64`, and the platform TLS trust store for HTTPS. Build for the receiving platform. The release checks exercise this path on macOS. Programs that explicitly run other executables still need their chosen commands. The separate `emit-script` interface remains available for inspecting and compiling Rust source directly. [Client backends](library-clients.md)
