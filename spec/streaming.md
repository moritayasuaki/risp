# Reading records incrementally

Use `csv-each`, `json-array-each` or `ndjson-each` when a file can exceed available memory. Each takes a UTF-8 path and a one-argument callback. The interpreter and standalone executable open the file once, pass records to the callback in order and close it on success, early stop or error.

| Primitive | Input | Callback argument |
| --- | --- | --- |
| `csv-each` | Comma-separated records, including the first row | `(List String)` |
| `json-array-each` | One top-level JSON array | `Json` |
| `ndjson-each` | One JSON value per nonblank line | `Json` |

The following script writes a JSON array as newline-delimited JSON. A `Unit` callback keeps reading. A `Bool` callback continues on `#t` and stops successfully on `#f`. A stopping callback can leave the rest of a file unread, including an invalid suffix. [Runnable source](../examples/stream-json.risp)

```risp
(def emit-record () ((record Json)) Unit
  (print (json-stringify record)))

(def main () ((source String)) Unit
  (json-array-each source (fn-val emit-record)))
```

```sh
printf '%s\n' '[{"name":"Alice"},{"name":"Bob"}]' > people.json
target/debug/risp examples/stream-json.risp people.json
```

A CSV record can span physical lines. A double quote inside a quoted field is written as `""`. LF, CRLF and CR end a record outside quoted fields. A blank record produces an empty list, a trailing comma produces an empty field, and a final record can end at EOF. JSON array elements can contain nested arrays, objects, escaped quotes and arbitrary JSON whitespace. NDJSON ignores whitespace-only lines and accepts a final line without a newline. JSON uses the same UTF-8, number, nesting and object-key rules as `json-parse`.

The decoder retains the current logical record or element plus a buffered file reader. One record must fit in memory. JSON decoding can briefly hold both the input for the element and its decoded value. The callback owns its argument and can allocate memory of its own. Reading ahead into the file buffer can fetch bytes from a later record. The decoder requests the next logical record after the current callback returns.

## Handling failures

The ordinary operations return `Unit`. A file-open, input, UTF-8 or parsing error raises `HostError` at the stream operation. The variants `try-csv-each`, `try-json-array-each` and `try-ndjson-each` return `(Pair Bool (Pair Unit String))`. Field 0 indicates success. On failure, field 1 of the inner pair describes the input error. A failure inside the callback propagates at the callback's own source location in all six operations. Earlier writes and other effects remain visible. A callback can open another stream while its input file is open.

## Rows and verification

A call includes the immediate effects of obtaining its path and callback, `read-file`, and the callback's invocation row. For example, the checker reports `(read-file (row 1))` for this function. A captured writer contributes `write-file` when invoked. A factory that logs while creating that writer contributes its logging effect when the callback operand is evaluated.

```risp
(def visit () ((path String) (callback (Fn (Json) Bool))) Unit
  (json-array-each path callback))
```

Lean proves the interpreter-style poll loop and the emitted iterator's separate reader-error channel produce identical ordered observations for each finite demand bound. The proof instantiates the staged callback contract, including captures, and bounds every event by the row above. It assumes matching decoded records and open/poll operations with the `read-file` effect. The executable Rust codecs, the JSON value representation and the general source-to-Rust path for streaming are covered by tests. The independent Lean source checker accepts a smaller I/O language. [Streaming theorems](../compiler/lean/IOStream.lean) · [Interpreter, native, effect-row and demand tests](../compiler/tests/streaming.rs) · [CLI file tests](../interpreter/tests/script_modules.rs)
