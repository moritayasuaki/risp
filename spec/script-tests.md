# Test a Risp script

Run the tests for the date-shifting example from the repository root.

```sh
target/debug/risp test examples/tests
```

The test module imports the same `shift` function as the script entry point. It checks leap-day arithmetic and rejects an invalid calendar date. [Example tests](../examples/tests/shift-date.risp) · [Date-shifting script](../examples/shift-date.risp)

Inside your own project, put test modules in `tests/` and run `risp test`. Each public function whose name begins with `test-` is one case. It takes no arguments or type parameters. Return `Bool` for a single check, or return `(Result Unit)` to give a failure message. The `std/test` helper `expect` takes a Boolean and the message to report when it is false. Use `let-ok` to combine checks and propagate an earlier failure.

```lisp
(import "std/test" expect)

(def test-trim () () (Result Unit)
  (expect (string-equal (string-trim "  hello ") "hello")
          "expected trim to remove surrounding spaces"))
```

`risp test` looks for `tests/` under the closest enclosing `risp.pkg`, or under the working directory for a standalone script. Pass a file, one or more test directories, or a package root to select tests explicitly. Discovery visits regular `.risp` files recursively in path order and runs each file’s cases in name order. It skips symlinks encountered during traversal. The test functions use the interpreter’s normal host, with file paths relative to the working directory.

A failed check, invalid test signature, module error or host error gives a nonzero exit. Other discovered cases still run after a failed check or a module that fails to load. An empty suite also exits nonzero. Successful cases and the count go to stdout. Failure details go to stderr.

## Find a source error

Run `risp check FILE` to check a script without running its entry point. A source diagnostic gives its class and zero-based byte offset, then the original file, one-based line and column, source line and caret. Columns count Unicode characters. Imported modules report positions within their own source. Standard input is labelled `<stdin>`. [Command-line diagnostics](risp-command-line.md#diagnostics-and-evidence)
