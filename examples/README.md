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

The generator lifts the word `1` and splices it into the public function. Its LF declaration proves `inc(41) = 42` by replaying the generated program. The release suite checks the LF proof and compares the exact generated residual with the distributed file. Lean proves that for every 32-bit input, the public wrapper calls the template and its nullary lifted helper, finishes cleanup and returns the wrapping increment. [Staged source](generated-inc.risp) · [Generated residual](generated-inc.residual.risp) · [All-input residual proof](GeneratedExample.lean)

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
