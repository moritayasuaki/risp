# Everyday scripting with Risp

The commands below start in the checkout and use `target/debug/risp`. Run `cargo build --locked --offline -p risp-interpreter` once to build it. If you install the executable on your path, use `risp` from any directory.

## Preview and run a backup

Build the backup script in a temporary directory. Run it from the directory whose files you want to select.

```sh
work=$(mktemp -d)
target/debug/risp build examples/backup.risp -o "$work/backup"
mkdir "$work/incoming"
printf 'service started\n' > "$work/incoming/service.log"
(
  cd "$work/incoming" || exit 1
  "$work/backup" --since 24h --dry-run '*.log'
  "$work/backup" --since 24h --output ../saved '*.log'
)
cat "$work/saved/service.log"
```

Each invocation prints `service.log`. Preview leaves the filesystem untouched. The second invocation creates the destination directory and copies the file. Files modified exactly at the cutoff qualify. Use `'**/*.log'` to include subdirectories. The script skips source symlinks and its output subtree. Use `"$work/backup" --help` for the complete interface. [Script](../examples/backup.risp) · [Options, paths and selection rules](cli.md)

## Append a timestamped log entry

```sh
target/debug/risp examples/append-log.risp events.log "started import"
target/debug/risp examples/append-log.risp events.log "finished import"
cat events.log
```

Each call appends one line for a single-line message. The first field is Unix time in seconds. Both lines remain in the file. To handle an unwritable path, use `let-ok` with `try-append-file` inside a Result-valued block. [Log script](../examples/append-log.risp) · [Appending, metadata and temporary files](everyday-os.md)

## Run a command with a deadline and retry failures

```sh
target/debug/risp examples/retry-command/main.risp \
  --attempts 3 --delay-ms 200 --timeout-ms 2000 -- printf '%s\n' 'ready to send'
```

This prints `ready to send` once. The command runs immediately. An unsuccessful attempt may be retried after 200 milliseconds, up to three attempts total. The timeout applies to each direct child. Arguments after `--` reach the child individually, including strings with spaces or shell punctuation. Use this pattern for commands whose effects you can safely repeat. The example includes its locked dependency. To use the callback helper in another Risp project, run `risp pkg add retry@1.0.0`. [Command project](../examples/retry-command/main.risp) · [Process and timeout behavior](everyday-os.md)

## Fetch a response and inspect its fields

```sh
target/debug/risp examples/fetch-text.risp https://example.org/
```

The script prints the response body and exits successfully for a 2xx status. A 404 still prints the server's body and exits with status 1. If the connection fails, the script prints the diagnostic to stderr and exits with status 1. Use `(http-status response)` for the integer code, `(http-body response)` for UTF-8 text, and `(http-headers response)` for the header object. [Fetch script](../examples/fetch-text.risp) · [HTTP API](library-clients.md)

## Find an error and run your own tests

```sh
target/debug/risp check examples/shift-date.risp
target/debug/risp test examples/tests
```

A source error includes its file, line, column, and a caret under the expression. A test can import the same function as the executable. The date example checks both a leap day and an invalid date. In a project, put zero-argument `test-*` functions in `tests/` and run `risp test`. A failed test makes the command exit unsuccessfully. [Test module](../examples/tests/shift-date.risp) · [Test runner and diagnostics](script-tests.md)
