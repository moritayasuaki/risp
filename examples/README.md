# Running the verified examples

Run these commands from the workspace root after `cargo tasks build`.

## Print a greeting

```sh
target/debug/risp run examples/hello-world.risp hello
```

The function calls `(print "Hello, world!")`. The only stdout output is the greeting and a newline. [Program](hello-world.risp) · [Streams, files and interrupts](../spec/risp-host-io.md)

## Build an app with a task runner written in risp

```sh
cargo tasks task-runner
target/risp-tasks --dry-run run
target/risp-tasks run
```

The preview lists the exact commands. The run ends with `lines 4  words 30  bytes 166` and leaves a native executable at `target/wordcount`. The runner executes trusted code with full local access. [Desktop app, task definitions and tests](task-runner/README.md)

## Filter a log or convert a CSV file

```sh
printf '%s\n' 'INFO ready' 'ERROR disk full' 'ERROR retry' | target/debug/risp examples/log-filter.risp
workdir=$(mktemp -d)
printf '%s\n' 'name,message' 'Ada,"hello, world"' > "$workdir/input.csv"
target/debug/risp examples/csv-to-json.risp "$workdir/input.csv" "$workdir/output.json"
cat "$workdir/output.json"
```

The filter prints both matching lines verbatim and writes `2` to stderr. Its checked source has the row `(print eprint next-line)`. Proofs describe its reads, writes, final count and behavior on failure. [Log filter](log-filter.risp) · [Lean proofs](LogFilter.lean)

The converter writes `[["name","message"],["Ada","hello, world"]]`. It checks the read and parse before opening the destination. To compile the same program and pass different paths to each run, use the following commands. [Converter](csv-to-json.risp) · [Script reference](../spec/scripting.md)

```sh
target/debug/risp emit-script examples/csv-to-json.risp > "$workdir/convert.rs"
rustc --edition=2024 "$workdir/convert.rs" -o "$workdir/convert"
"$workdir/convert" "$workdir/input.csv" "$workdir/output.json"
```

## Stream a JSON file

The [streaming example](stream-json.risp) emits one JSON array element per line and keeps one element at a time. For an NDJSON file, use the same callback with `ndjson-each`. [Streaming reference](../spec/streaming.md)

## Dates, HTTP and SQLite

```sh
target/debug/risp examples/shift-date.risp 2024-03-01 -1
target/debug/risp examples/record-note.risp notes.sqlite "Today's note"
```

The first command prints `2024-02-29`. The second creates the notes table if needed and saves the text as one row. Run it again with another note to append a row. In `risp repl`, the following forms read back the notes from the same directory.

```lisp
(import "std/sqlite" sqlite-query)
(let result (Pair Bool (Pair Json String))
  (sqlite-query "notes.sqlite" "SELECT body FROM notes ORDER BY rowid" (list Json)))
(if (field result 0)
    (print (json-stringify (field (field result 1) 0)))
    (eprint (field (field result 1) 1)))
```

To fetch text from a URL, pass it to `risp examples/fetch-text.risp`. The example prints the response body followed by LF and returns success for a 2xx status. It reads the numeric status and body through named response accessors. [Date shift](shift-date.risp) · [Record a note](record-note.risp) · [Fetch text](fetch-text.risp)

## Pipe binary data between commands

For a child that may need another attempt, the retry example accepts a count, delay, timeout and literal child arguments. Its pinned dependency runs offline. [Retry a child command](retry-command/README.md)

```sh
target/debug/risp examples/binary-pipeline.risp input.bin archive.txt
```

This example connects gzip's output directly to base64's input and writes the encoded archive to the destination. The source can contain any bytes. The script inspects each child’s exit status. The receiving machine needs the two commands named by the script. [Source](binary-pipeline.risp) · [Pipeline and byte operations](../spec/binary-pipelines.md)

## Back up matching files

To preview files modified in the last 24 hours, run `target/debug/risp examples/backup.risp --since 24h --dry-run '*.log'`. Remove `--dry-run` to copy the selected files to `backup`, or set a destination with `--output DIR`. [Recent-file backup](backup.risp) · [Runnable walkthrough and options](../spec/cli.md)

```sh
target/debug/risp examples/backup-files.risp 'logs/**/*.log' backup
target/debug/risp effects examples/backup-files.risp main
```

From the project root, this copies files such as `logs/web/app.log` and `logs/jobs/app.log` to `backup/logs/web/app.log` and `backup/logs/jobs/app.log`. It creates the necessary directories and preserves the file bytes. If there are no matches it finishes successfully. The effects are `(copy-file make-dir glob)`. [Source](backup-files.risp) · [Glob syntax and error handling](../spec/risp-host-io.md#filesystem-behavior)

## Log events, retry commands and test scripts

```sh
target/debug/risp examples/append-log.risp events.log "finished import"
target/debug/risp examples/retry-command/main.risp --attempts 3 --timeout-ms 2000 -- printf '%s' 'hello, world!'
target/debug/risp test examples/tests
```

The log script appends a timestamp and a message to each line. The retry example passes the arguments after `--` to the child and stops on its first success. The test command runs Risp test functions against the date script. [Everyday scripting guide](../spec/everyday-scripting.md)

## Edit a function

The draft contains a function named `inc` with parameter `x : U32` and an expression hole in its body. The [risp driver](../tools/verify/draft.risp) asks the Lean editor to fill the hole with `["add","x","1"]`, checks the new revision and passes the result to the kernel.

```sh
target/debug/risp tasks verify-host
target/debug/risp tools/verify/draft.risp increment
# (def inc () ((x U32)) U32 (add x 1))
```

The driver compares the rendered source byte for byte with [increment.risp](increment.risp). Lean proves that the editor replacement and serialization produce the exact ordinary source in `increment.risp`. It then proves the result of invoking that program for every word input. The build also compares the distributed JSON with the snapshot used by the theorem. [Editor example proof](EditorExample.lean)

## Interpret and compile

```sh
workdir=$(mktemp -d)
target/debug/risp run examples/increment.risp inc '(word 41)'
target/debug/risp run examples/increment.risp inc '(word 4294967295)'
.lake/build/bin/coreCheck examples/increment.risp certify inc --steps 64 '(word 41)'
target/debug/risp emit examples/increment.risp > "$workdir/module.rs"
.lake/build/bin/CompilerCheck module examples/increment.risp "$workdir/module.rs"
```

The two calls return `(word 42)` and `(word 0)`. Lean proves that preparing the original bytes succeeds and that the initialized machine returns the wrapping sum for every `UInt32` input. It also proves the outcomes for a zero step budget and an invalid Boolean argument. The compiler check compares the complete emitted Rust file with the verified translation. [Interpreter proofs](Examples.lean) · [Compiler guide](../compiler/README.md)

## Generate an increment function

```sh
target/debug/risp check examples/generated-inc.risp
target/debug/risp residual examples/generated-inc.risp
target/debug/risp run examples/generated-inc.risp inc '(word 41)'
```

The generator lifts the word `1` and splices it into the public function. Its LF declaration proves `inc(41) = 42` by replaying the generated program. The distributed residual preserves the names in the original all-input proof. The release suite checks the LF proof and compares CMTT output byte for byte with that file after renaming the two helpers and the wrapper parameter to their CMTT names. Lean proves that for every 32-bit input, the public wrapper calls the template and its nullary lifted helper, finishes cleanup and returns the wrapping increment. [Staged source](generated-inc.risp) · [Generated residual](generated-inc.residual.risp) · [All-input residual proof](GeneratedExample.lean)

## Count an improper list

```sh
target/debug/risp run stdlib/core.risp spine '(datum (cons (num 7) (sym tail)))'
lake build EditorExample GeneratedExample LibraryPreparation CompilerCheck
```

The call returns `(word 1)`. The standard-library theorem covers every valid portable datum, including empty lists and improper tails, and includes cleanup of the caller's argument. [Standard-library proofs](../stdlib/LibraryPreparation.lean)

## Print and echo text

```sh
target/debug/risp run examples/hello-world.risp hello
printf 'first\r\n\nlast' | target/debug/risp run examples/text-io.risp echo
lake build IOExamples
```

The greeting writes `Hello, world!` and one LF. Echo writes `first`, a blank line and `last`, each followed by LF. Its proof covers every finite sequence of successful line reads ending in EOF. It accounts for each input request, each printed line, and the final EOF poll. [Risp source](text-io.risp) · [Example proofs](IOExamples.lean)

## Choose an effect handler

[handlers.risp](handlers.risp) separates a request to log a message from the decision to print it, save it or discard it. Inspect the rows and try the console and quiet versions.

```sh
risp effects examples/handlers.risp greet
risp effects examples/handlers.risp console
risp run examples/handlers.risp console
risp run examples/handlers.risp quiet
printf 'Ada\n' | risp examples/handlers.risp
risp test examples/tests/handlers.risp
```

The rows are `(Log)` and `(print)`. The console prints `Hello, world!` and the quiet version produces no output. The final script handles two requests, reading a name and printing `Hello, Ada`. [Handler scope, linearity and proofs](../spec/risp-host-io.md#custom-effect-handlers)

### Inspect the answer after resuming

[resume.risp](resume.risp) supplies Unit to each request. The handler uses the final U32 answer, prints the request label and adds one. The body finishes first, followed by the second clause and then the first. [handler-callbacks.risp](handler-callbacks.risp) passes a function to an operation and gets a closure back.

```sh
risp examples/resume.risp                                     # body, second, first, 42
risp effects examples/handler-callbacks.risp logger            # ()
risp effects examples/handler-callbacks.risp logger --stage 1  # (print)
risp build examples/handler-callbacks.risp -o target/logger
target/logger                                                # info: ready
risp test examples/tests/resume.risp
```

### Trace a callback and the code after resume

In [handler-round-trip.risp](handler-round-trip.risp), a handler receives a writer and resumes with a callback that adds `got ` to each message. The callback writes to the original path. The handler prints `saved` to stderr only after the write succeeds.

```sh
lake build handlerCheck
src=examples/handler-round-trip.risp
risp emit "$src" > target/round-trip.rs
.lake/build/bin/handlerCheck trace "$src" target/round-trip.rs main --arg log --input hello
```

The [Lean validator](../tools/verify/artifact/README.md#handler-translation-validation) runs this trace on a virtual filesystem. Add `--partial-write 1 2 --state` to keep just the first two bytes of `got hello` and see why the final message is skipped.

### Nest handlers and repeat a request

[handler-nested.risp](handler-nested.risp) installs two loggers around an audit handler. The closest logger handles the request. After resuming, it passes the message to the outer logger.

[handler-recursive.risp](handler-recursive.risp) counts down from three. Each request resumes immediately and leaves a message to print after the rest of the body finishes. The last request finishes first.

```sh
risp examples/handler-nested.risp
risp examples/handler-recursive.risp
lake build handlerCheck
src=examples/handler-recursive.risp
risp emit "$src" > target/handler-recursive.rs
.lake/build/bin/handlerCheck trace "$src" target/handler-recursive.rs main
```

Look for three distinct `Create` and `Resume` pairs followed by `body` on stdout and `1`, `2`, `3` on stderr. Add `--partial-write 0 2 --state` to the trace command to simulate a failed write of `body`. Only `bo` reaches stdout and stderr stays empty.

### Follow recursive calls through a handler

In [handler-tree.risp](handler-tree.risp), each branch adds the results of two recursive calls. Its handler logs the depth after both return. In [handler-mutual.risp](handler-mutual.risp), `ping` and `pong` call each other and send requests to one outer logger.

```sh
lake build handlerCheck
check=.lake/build/bin/handlerCheck
src=examples/handler-tree.risp
target/debug/risp emit "$src" > target/tree.rs
"$check" trace "$src" target/tree.rs tree --arg 2 --result

src=examples/handler-mutual.risp
target/debug/risp emit "$src" > target/mutual.rs
"$check" effects "$src" main
"$check" trace "$src" target/mutual.rs main --arg log --input "$(printf 'write\nhello')" --state
```

The tree returns `4` after logging `1`, `1`, `2`. The second program writes `hello` to the virtual file `log`, then logs `pong`, `ping`, `pong`, `ping`. Try adding `--partial-write 2 2` to keep only `he` and skip all four logs. With `--depth 3` instead, the preview stops at `cutoff` before it reaches the file. [Trace options and proof scope](../tools/verify/artifact/README.md#trace-general-recursion)

### Pass a callback through recursive handlers

[handler-higher.risp](handler-higher.risp) passes a named callback to a recursive worker. Three calls to `(invoke visit ...)` send requests to the same handler. It prints `done` at the base case and logs `1`, `2`, `3` as the clauses finish.

[handler-higher-mutual.risp](handler-higher-mutual.risp) passes a closure between `send` and `receive`. It remembers the file path and takes the text as its argument. Preview the write on a virtual filesystem with the [Lean checker](../tools/verify/artifact/README.md#trace-higher-order-recursion).

```sh
lake build handlerCheck
src=examples/handler-higher-mutual.risp
target/debug/risp emit "$src" > target/relay.rs
.lake/build/bin/handlerCheck effects "$src" main
.lake/build/bin/handlerCheck trace "$src" target/relay.rs main --arg log --input hello --state
```

The trace shows four `Create` and `Resume` pairs, a write of `hello` to `log` and the labels `save`, `send`, `receive`, `send` on stderr. Add `--partial-write 1 2` to see why the file contains only `he` and stderr stays empty on failure.

## Pass callbacks through a handler

In [handler-pipeline.risp](handler-pipeline.risp), each `Decorate.send` operation takes a number, a callback and a separator. Its handler resumes with a closure that adds a prefix and calls the previous callback. The other clause, `Decorate.line`, reads one line. The generic worker returns its original final argument, `"done"`.

```sh
src=examples/handler-pipeline.risp
printf 'hello\n' | target/debug/risp "$src"
lake build handlerCheck
target/debug/risp emit "$src" > target/pipeline.rs
.lake/build/bin/handlerCheck trace "$src" target/pipeline.rs main --input hello
```

The first line on stdout is `3-2-1-hello`. The suspended clauses then log `1`, `2`, `3` to stderr before `main` prints `done`. The trace shows four separate continuation IDs.

| Try next | What to look for |
| --- | --- |
| [handler-multi.risp](handler-multi.risp) | Supply two lines. The read and echo clauses share a handler, and the echo logs appear in reverse order. |
| [handler-generic.risp](handler-generic.risp) | One recursive definition handles both a String and a U32. [Check termination](../tools/verify/artifact/README.md#check-a-termination-bound). |
| [handler-contexts.risp](handler-contexts.risp) | Both callbacks take a String. Each call to the recursive worker needs only its own handler. |

## Check every possible input

[handler-line-tail.risp](handler-line-tail.risp) prints each nonempty suffix, then logs the suffixes in reverse as the handlers return. [Check every input](../tools/verify/artifact/README.md#input-dependent-recursion) or run it directly.

```sh
printf '猫🌍\n' | risp examples/handler-line-tail.risp
```

The output on stdout is `猫🌍` then `🌍`. The two lines on stderr arrive in the opposite order. `(string-tail s)` removes one Unicode scalar and leaves an empty string unchanged. Test for empty input before recursing.

[handler-indirect-tail.risp](handler-indirect-tail.risp) sends a shorter string through `(invoke f (string-tail s))`. Its callback passes that suffix unchanged to the next worker. [handler-closure-tail.risp](handler-closure-tail.risp) uses a lambda that captures a file path. [Verify both examples and trace their resumptions](../tools/verify/artifact/README.md#shortening-a-string-through-a-callback) on the virtual host. Running the closure example directly replaces the given file.

[handler-lex.risp](handler-lex.risp) uses two strings as nested counters. Each time the outer string shrinks, the inner one can restart with a fresh line. [handler-lex-closure.risp](handler-lex-closure.risp) reverses the parameters in a closure and reloads the inner string from a captured path. [Check and trace both examples](../tools/verify/artifact/README.md#lexicographic-recursion) using a virtual file. Running the second example directly overwrites the supplied path.

[handler-sct.risp](handler-sct.risp) invokes a callback with `y` and the tail of `x`. Two trips through the callback shorten both strings. [handler-sct-closure.risp](handler-sct-closure.risp) also scans a file after each swap. [Try size-change termination and trace both examples](../tools/verify/artifact/README.md#size-change-termination) using a virtual host. Running the closure directly overwrites the supplied path.

[handler-antichain.risp](handler-antichain.risp) rotates four labels while consuming two strings through a callback. A signal changes which label survives. [Compare the two traces](../tools/verify/artifact/README.md#antichains-and-signals) and see how subsumption reduces the number of graphs needed for the proof.

[handler-symbolic.risp](handler-symbolic.risp) sets four independent flags as it visits two strings. [Run with and without a signal](../tools/verify/artifact/README.md#symbolic-callbacks) to see how the callback resumes, prints and unwinds. The symbolic checker groups the possible flag changes when proving termination.

[handler-correlated.risp](handler-correlated.risp) lights pairs of lamps through a callback. [Try the two signal schedules](../tools/verify/artifact/README.md#correlated-callbacks) and see how the termination checker keeps each pair together in a binary decision diagram.

[handler-reordered.risp](handler-reordered.risp) passes all left lamps before the right lamps. [Compare both versions](../tools/verify/artifact/README.md#dynamic-variable-reordering) to see how the checker groups related decisions while keeping the same signal and resumption behavior.

[handler-file-tail.risp](handler-file-tail.risp) reads a line, replaces the file at the supplied path, then visits the file contents using two mutually recursive functions. The [virtual host](../tools/verify/artifact/README.md#input-dependent-recursion) lets you inspect the writes without changing your files.

[handler-descent.risp](handler-descent.risp) reads and prints one line per step. Its handler logs the labels in reverse order as the resumptions finish. [Check 300 steps and trace two](../tools/verify/artifact/README.md#check-a-termination-bound) without supplying a depth.

[handler-inputs.risp](handler-inputs.risp) reads a prefix from a file and retries an empty name twice. The certificate covers every prefix and every sequence of lines for the given path. The checker needs no file or stdin.

```sh
lake build handlerCheck
src=examples/handler-inputs.risp
target/debug/risp emit "$src" > target/inputs.rs
.lake/build/bin/handlerCheck terminates "$src" target/inputs.rs main --arg greeting
```

The checker derives a height of four. Add `--depth 3` to see why the final retry needs another call. To inspect exact file bytes and resumption order, [trace a write followed by a read](../tools/verify/artifact/README.md#arbitrary-lines-and-files) on the virtual host. Running [handler-file-input.risp](handler-file-input.risp) directly replaces the file at the supplied path.

[handler-guards.risp](handler-guards.risp) reads two labels and swaps them if only the backup has text. The recursive call receives a first label already known to be nonempty. [Check the depth-3 proof and trace both resumptions](../tools/verify/artifact/README.md#string-comparisons).

[handler-equations.risp](handler-equations.risp) doubles a drum cue if two copies spell `ドンドン`. [Prove it terminates for every cue](../tools/verify/artifact/README.md#repeated-strings-and-concatenation) and trace a failed write after the resumption.

[handler-complete.risp](handler-complete.risp) requires one label to have two different endings before it can recurse. [Check the long prefix and trace the output](../tools/verify/artifact/README.md#complete-string-decision) at depth 2.

## Pass an I/O callback

`destination` returns a function of type `(Fn (String) Unit)`. `send-line` reads the text and calls that function with `(invoke emit (read-line))`. The following command chooses the printing callback.

```sh
printf '%s\n' 'Hello from a callback' | target/debug/risp run examples/callback-io.risp route '(boolean #f)'
```

Passing `(boolean #t)` writes the input line to `saved.txt` in the working directory. The `route-on-signal` entry uses a pending signal to choose between the two destinations. Lean proves the callback’s request order, inferred row and final file contents from the checked-in source. [Source](callback-io.risp) · [Proofs](CallbackIO.lean)

The entries `send-stdout` and `send-file` pass fixed callbacks to the same `send-line` function. Querying their rows shows how the callback’s effects are substituted at each call. [Specialization example](callback-rows.risp)

```sh
target/debug/risp effects examples/callback-rows.risp send-line    # (read-line (row 0))
target/debug/risp effects examples/callback-rows.risp send-stdout  # (print read-line)
target/debug/risp effects examples/callback-rows.risp send-file    # (read-line write-file)
```

## Make a writer for a file path

`writer` takes a path, logs `opening` to stderr, and returns a callback that writes its argument to that file. `acquire` lets the caller choose the factory. The `save-line` entry obtains a writer and supplies one line of input. [Source](factory-io.risp) · [Lean proofs for arbitrary paths and text](FactoryIO.lean)

```sh
src=examples/factory-io.risp
target/debug/risp lf/contracts/writer-factory.risp "$src"
target/debug/risp effects "$src" writer             # (eprint)
target/debug/risp effects "$src" writer --stage 1   # (write-file)
printf '%s\n' 'Hello, world!' | target/debug/risp run "$src" save-line '(string "greeting.txt")'
```

The last command writes the thirteen bytes of `Hello, world!` to `greeting.txt`. The nullary `run` entry uses `saved.txt`. The `prepare-only` entry obtains and discards that writer, logging once and leaving the file untouched.

The proof command prints `Proved (writer-logs-then-writes)`. Try swapping `path` and `text` in a copy of the callback and passing that copy's path to the same contract script. Both effect rows still match, but the contract rejects the swapped destination. [LF contract](../lf/contracts/writer-factory.risp)

## Resume a continuation exactly once

The script below captures the output path in a fresh continuation. With the default signal settings it logs `reading` to stderr, reads one line and writes the line's contents to the path. If the signal poll reports a pending signal, it writes `interrupted` instead. Both branches consume the same continuation. [Source](continuation-io.risp) · [Control typing rules](../spec/risp-host-io.md#linear-continuations)

```sh
work=$(mktemp -d)
src=examples/continuation-io.risp
target/debug/risp check "$src"
target/debug/risp effects "$src" dispatch
printf '%s\n' 'hello' | target/debug/risp "$src" "$work/interpreted.txt"
target/debug/risp build "$src" -o "$work/deliver"
printf '%s\n' 'hello' | "$work/deliver" "$work/compiled.txt"
cmp "$work/interpreted.txt" "$work/compiled.txt"
```

In a copy of the example, change `(resume k "interrupted")` to `(unit)`. Running `risp check` rejects that branch because it could return while its continuation is still owed.

## Call a reusable closure before resuming

`prefixer` captures a prefix and returns a function that prepends it to each line. `send-two` calls that function twice. Each invocation allocates and resumes its own continuation. The first result goes to stdout. The second is supplied to the outer continuation, which writes it to the chosen path. [Source](continuation-callbacks.risp)

```sh
work=$(mktemp -d)
src=examples/continuation-callbacks.risp
printf 'first\nsecond\n' | target/debug/risp "$src" "$work/interpreted.txt"
target/debug/risp build "$src" -o "$work/send-two"
printf 'first\nsecond\n' | "$work/send-two" "$work/compiled.txt"
cmp "$work/interpreted.txt" "$work/compiled.txt"
cat "$work/compiled.txt"
```

Each run logs `opening` to stderr, prints `> first`, and writes the bytes of `> second` to the output file. With only one input line, the first print succeeds, the second read reports EOF, and the outer continuation never writes the file. [Proofs and verification commands](../spec/verification.md#linear-cps-control)

## Forward a continuation to a selected reader

`choose` selects a named stdin reader or a closure that captures the source path, depending on a signal poll. Its final expression, `(invoke f k)`, transfers the waiting writer to that reader. On a successful read the writer resumes once and saves the text. With the default signal settings the script reads stdin. [Source](continuation-forward.risp)

```sh
work=$(mktemp -d)
src=examples/continuation-forward.risp
printf 'hello\n' | target/debug/risp "$src" "$work/source" "$work/interpreted"
target/debug/risp build "$src" -o "$work/forward"
printf 'hello\n' | "$work/forward" "$work/source" "$work/compiled"
cmp "$work/interpreted" "$work/compiled"
cat "$work/compiled"
```

## Use one relay with two answer types

The first call to `relay` delivers a string to a callback that writes the file and returns a count. The second call delivers that count to a callback that returns a status string. With the default signal settings the reader takes one line from stdin. Each run below prints `saved: 1` and writes `hello` to its destination. [Source](polymorphic-cps.risp) · [Generic relay proof](ContinuationPoly.lean)

```sh
work=$(mktemp -d)
src=examples/polymorphic-cps.risp
printf 'hello\n' | target/debug/risp "$src" "$work/source" "$work/interpreted"
target/debug/risp build "$src" -o "$work/relay"
printf 'hello\n' | "$work/relay" "$work/source" "$work/compiled"
cmp "$work/interpreted" "$work/compiled"
```
