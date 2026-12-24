# Scripting in Risp

Run `risp FILE args...` to invoke a public `main`. Declare each argument as a `String` for fixed arity, or accept a single `(List String)` to handle any number. A `Unit` result exits successfully. A `U32` result supplies the exit status through its low eight bits. A `(Result Unit)` or `(Result U32)` entry handles success the same way and prints its diagnostic to stderr with exit status 1 on failure. The shell handles quoting, so `"two words"` reaches Risp as one string. `risp emit-script FILE` builds the same entry into standalone Rust. [Command line](risp-command-line.md) · [Runnable examples](../examples/README.md)

Use `(let name expression)` to infer a local type. In a result-producing block, `(let-ok name expression)` binds the success value and propagates a diagnostic from the first failure. [Results and error handling](results.md)

## Strings and paths

| Expression | Result |
|---|---|
| `(string-equal a b)`, `(string-contains text needle)` | Case-sensitive Boolean comparison or substring test |
| `(string-concat a b)`, `(string-trim text)` | Concatenation or removal of leading and trailing Unicode whitespace |
| `(string-tail text)` | A new string without its first Unicode scalar. Empty input gives `""`. For example, `(string-tail "猫🌍")` gives `"🌍"`. |
| `(string-split text separator)`, `(string-join parts separator)` | Split at literal occurrences, retaining empty fields, or join a list of strings |
| `(parse-u32 text)`, `(format-u32 n)` | Parse unsigned decimal into `(Pair Bool U32)` or format a word as decimal text |
| `(path-join base part)`, `(path-parent path)`, `(path-name path)` | Lexical platform path operations. A missing parent or final component gives the empty string |

Text inspection preserves a local or field for later use. For example, `(string-contains line "ERROR")` can be followed by `(print line)`. A failed or overflowing `parse-u32` returns false and zero. [Log filter](../examples/log-filter.risp)

## Collections

`(list T e...)` constructs a homogeneous `(List T)`. `(map-empty T)` constructs a `(Map T)` with string keys. List indices start at zero. Maps enumerate their keys in sorted order.

| Expression | Behavior |
|---|---|
| `(list-push xs value)`, `(map-put m key value)` | Consume the collection and return the updated value. A repeated key replaces its former value. |
| `(list-len xs)`, `(map-len m)` | Return the length as a word. |
| `(list-get-or xs index default)`, `(map-get-or m key default)` | Return an element or the supplied default. Operands, including the default, evaluate in order. |
| `(map-has m key)`, `(map-keys m)` | Test membership or return a list of keys. |
| `(for-each item xs body)` | Evaluate the list once, then run a Unit-valued body once per element in order. The loop returns Unit. |

Use `list-map` to transform every element. This function turns a CSV row into a JSON array, keeping the original cell order.

```lisp
(def as-array () ((row (List String))) Json
  (json-array (list-map row (lambda ((cell String)) Json (json-string cell)))))
```

Use `list-filter` to keep selected elements, `list-fold` to carry an accumulator, or `list-sort-by` for a stable sort that evaluates a key once per item. [Collection helpers](collection-helpers.md)

## Imports and data files

Imports in ordinary definition files resolve relative to the importing file. `(import "helpers.risp" parse (save as store))` imports two names with a local alias for `save`. `(export parse save)` selects the module's public definitions. Without an export list, the file's own definitions are public. A standard module name such as `"std/json"`, `"std/csv"` or `"std/core"` also works outside the source checkout.

| Operation | Interface |
|---|---|
| `json-parse`, `csv-parse` | Decode a string into a `Json` value or `(List (List String))`. Return `(Pair Bool (Pair value diagnostic))`. |
| `json-stringify`, `csv-stringify` | Encode a JSON value or rows of strings. |
| `json-null`, `json-bool`, `json-string`, `json-array`, `json-object` | Construct a JSON value. Arrays contain JSON values. Objects take a `(Map Json)`. |
| `json-number` | Validate an exact JSON decimal spelling and return a tagged result. |
| `json-kind`, `json-get` | Inspect the kind or look up an object key. The lookup's Boolean distinguishes a missing key from an explicit JSON null. |
| `json-as-string`, `json-as-number`, `json-as-bool`, `json-as-array`, `json-as-object` | Project a value into the named type, returning `(Pair Bool T)`. The number projection returns the original decimal spelling. |
| `(import "std/json")`, `(import "std/csv")` | Supply `json-read-file`, `json-write-file`, `csv-read-file` and `csv-write-file`. Each returns the same tagged success or diagnostic as a recoverable host operation. |

JSON decoding retains the last occurrence of a repeated key and bounds nesting at 128. Object output uses sorted keys. CSV accepts CR, LF or CRLF record endings, doubled quotes and quoted multiline fields. The encoder emits CRLF. A blank record represents zero fields, and a record containing only `""` represents one empty field. Both codecs handle whole values in memory. [JSON file helpers](../stdlib/json.risp) · [CSV file helpers](../stdlib/csv.risp)

## File automation

The recent-file backup accepts flags, validates durations, checks modification times and previews selected paths before copying. Its `std/cli` argument declarations also generate its `--help` text. [Command-line options and recent-file backups](cli.md)

| Task | Expression |
|---|---|
| Copy a regular file, including binary data | `(copy-file source destination)` |
| Move a file or rename a directory tree | `(rename-path source destination)` |
| Delete a file or symlink | `(remove-file path)` |
| Create a directory and its missing parents | `(make-dir path)` |
| Remove an empty directory | `(remove-dir path)` |
| Find matching paths below a directory | `(glob directory "**/*.log")` |

These primitive names and their `try-` forms are reserved. An older user-defined helper named `copy-file` can be renamed to `copy-text-file` to keep its UTF-8 behavior.

`try-remove-dir` lets a script handle a nonempty directory and continue. A missing glob match returns an empty list. Globs support `*`, `?`, character classes and recursive `**`. Matching is case-sensitive and results have stable lexical order. The returned paths are relative to the directory supplied by the caller. [Full filesystem semantics](risp-host-io.md#filesystem-behavior)

The backup example takes a pattern relative to the current directory and a separate destination. It preserves directory structure so that two files with the same basename both survive. Quote the pattern to pass it through the shell unchanged.

```sh
target/debug/risp examples/backup-files.risp 'logs/**/*.log' backup
```

The script copies each match as a regular file and stops on a host error. Earlier copies remain on disk. Its inferred effects are `(copy-file make-dir glob)`. [Backup script](../examples/backup-files.risp)

## Files, environment and child processes

Use `(try-read-file path)` or `(try-write-file path text)` to handle a failure in the script. Inspect the success flag before using the value or diagnostic. `list-dir` returns sorted names, `env-get` distinguishes an absent variable from an empty value, and `run-process` accepts separate executable and argument values. It returns the child status plus its two captured streams.

```lisp
(def main () ((program String) (argument String)) Unit
  (begin (let child (Pair U32 (Pair String String))
           (run-process program (list String argument)))
         (eprint (format-u32 (field child 0)))))
```

Each host operation has a recoverable `try-` spelling and the same inferred effect in either form. Child processes use the working directory and environment of the caller. [Host behavior and effect proofs](risp-host-io.md)

## Data processing and project tools

- Bind local values with inferred types and propagate a failed operation with `let-ok`. [Results](results.md)
- Map, filter, fold or stably sort lists using callbacks and captured closures. [Collection helpers](collection-helpers.md)
- Inspect raw bytes and stream them between concurrent child processes. [Binary I/O and pipelines](binary-pipelines.md)

- Work with signed integers, binary64 floats and ISO calendar dates, including checked arithmetic and day differences. [Numbers and dates](numbers-dates.md)
- Visit a CSV, JSON array or NDJSON file incrementally with an effect-polymorphic callback. [Streaming](streaming.md)
- Match or replace text, call HTTP services and query SQLite databases with bound parameters and transactions. [Regex, HTTP and SQLite](library-clients.md)
- Evaluate an expression interactively, inspect its inferred type or effects and distribute a project with its exact dependencies. [REPL and packages](tooling.md)
