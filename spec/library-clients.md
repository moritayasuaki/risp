# Regular expressions, HTTP and SQLite

The original client functions use the scripting convention `(Pair Bool (Pair T String))`. Use `let-ok` to extract the payload or propagate the diagnostic in a Result-returning block. The regex operations are pure. The HTTP and SQLite modules issue host requests in the existing `run-process` row. The default interpreter and `risp build` implement those standard-library requests with native APIs. Embedding hosts can supply their own implementations.

## Regular expressions

Regex operations are available in every ordinary module. This expression replaces each matching pair in the text and returns the string `Ada=42, Jo=7` in the success payload.

```lisp
(regex-replace "([A-Za-z]+):([0-9]+)" "Ada:42, Jo:7" "$1=$2")
```

| Call | Success payload |
| --- | --- |
| `(regex-test pattern text)` | A Boolean indicating whether any substring matched |
| `(regex-find pattern text)` | A list containing the first whole match followed by its capture groups. An unmatched group contributes an empty string. An empty list means the search found no match. |
| `(regex-find-all pattern text)` | All non-overlapping whole matches, in order |
| `(regex-split pattern text)` | Fields between matched separators, including empty edge fields |
| `(regex-replace pattern text replacement)` | Text with all matches replaced. Use `$0` for the whole match, `$1` onward for capture groups and `$$` for a dollar sign. |

The matcher operates on Unicode scalar values. It supports literal characters, dot (except LF), bracket classes and ranges, grouping, non-capturing groups, left-to-right alternation and greedy or lazy repetitions. Counted repetitions accept `{n}`, `{n,}` and `{n,m}`. The anchors `^` and `$` match the start and end of the entire string. The digit, whitespace and word classes and word boundaries use ASCII definitions. Write a regex backslash twice in a Risp string, as in `"\\d+"`. Global operations advance one Unicode scalar after a zero-length match and include an empty end match when applicable.

Backreferences in patterns, lookaround and inline flags produce a diagnostic. Compilation also checks pattern size (32,768 bytes), group depth and capture count (64 each), repetition counts (1,000) and expanded program size. Each call compiles its pattern.

## HTTP requests

```lisp
(import "std/http" http-get http-request http-post-json)
```

- `(http-get url)` fetches one HTTP or HTTPS URL.
- `(http-request method url headers body)` accepts a method string, a `(Map String)` of headers and a UTF-8 request body. Use `""` for an empty body.
- `(http-post-json url value)` serializes a `Json` value and sets the content type to `application/json`.

The success payload is a JSON object with `status` (number), `headers` (object of lowercased header names to arrays of values) and `body` (UTF-8 text). A 404 is a successful exchange carrying status 404. Malformed URLs, connection errors, a missing transport or invalid UTF-8 produce a failed result. HEAD has an empty response body. The client makes one request and exposes redirects to the caller.

For scripts that need individual fields, `http-get-response`, `http-request-response` and `http-post-json-response` take the same arguments as their counterparts above. They return a `Result`. Bind the response once and read its fields by name.

```lisp
(import "std/http" http-get-response http-success)

(def main () ((url String)) (Result U32)
  (begin
    (let-ok response (http-get-response url))
    (print (http-body response))
    (ok (if (http-success (http-status response)) 0 1))))
```

`http-status` yields a `U32`, `http-body` yields a `String`, and `http-headers` yields the header object as `Json`. All three inspect their operand, so a script can read fields in any order or more than once. A local binding infers the response type. Its explicit form is `(Pair U32 (Pair Json String))`. The accessors are pure kernel operations. Import `http-success` from `std/http` to test whether a numeric status falls between 200 and 299 inclusive. Connection and decoding errors propagate through `let-ok`. A 404 response still supplies its body and status. [Runnable fetch script](../examples/fetch-text.risp)

The interpreter and deployed executables use libcurl directly. Raw Rust produced by `emit-script` and compiled with plain rustc uses the curl executable (7.83 or later). Both use the platform TLS and proxy configuration and send `User-Agent: Risp/0.9` unless the caller supplies a User-Agent. The adapter limits connection setup to ten seconds and the whole exchange to thirty seconds. It passes the request body literally, including an initial `@`. This text interface buffers request and response bodies and rejects a NUL byte in the request body. The raw Rust fallback also inherits the operating system’s argument size limit. [Runnable text fetch](../examples/fetch-text.risp) · [Library](../stdlib/http.risp)

## SQLite files and transactions

```lisp
(import "std/sqlite" sqlite-query sqlite-execute sqlite-transaction)
```

| Call | Success payload (JSON) |
| --- | --- |
| `(sqlite-query path sql params)` | `{"columns":[...],"rows":[[...],...]}` for a result-producing statement. Rows retain column order and duplicate names. |
| `(sqlite-execute path sql params)` | `{"changes":n,"lastrowid":id}` for a statement without result columns |
| `(sqlite-transaction path statements)` | An array of execute results in input order. All statements in the batch commit together. |

Use `?` placeholders and pass a `(List Json)` of values. For example, `(sqlite-query db "SELECT body FROM notes WHERE body = ?" (list Json (json-string term)))` passes the search term as data. String, number, Boolean and null parameters map to SQLite scalar values. Represent a BLOB with an object such as `{"$blob":"00ff"}`. Blob results use the same encoding. Integers must fit SQLite's signed 64-bit range.

A transaction takes a `(List Json)` of objects, each with a `sql` string and an optional `params` array. If a statement fails, earlier writes in that batch roll back. The adapter controls transaction boundaries and rejects SQL that explicitly begins, commits, rolls back, saves or attaches another database. Each operation opens its own connection and waits up to five seconds for a database lock. Use a filesystem path to preserve data across calls. A `:memory:` database lasts one call.

The interpreter and `risp build` use SQLite directly through parameterized prepared statements. Plain rustc builds of `emit-script` output invoke the installed `risp` command on the executable search path. Its bundled Risp adapter sends the path, mode, SQL and JSON parameters to the same native service. The low-level `sqlite-driver-args` operation produces the arguments for this `risp` command. Use `risp build` to deploy a SQLite application on a machine with just the runtime libraries. All three modes buffer query results in memory. [Runnable note recorder](../examples/record-note.risp) · [Library](../stdlib/sqlite.risp) · [Risp adapter](../stdlib/sqlite-request.risp)

## Verification

`risp tasks check` exercises both execution modes against real temporary SQLite databases and a recorded HTTP transport. It checks bound parameters, rollback, error status, literal request arguments, duplicate response headers, regex behavior and compilation of the separately constructed comparison image. `risp tasks check-http` additionally runs real requests using a temporary loopback server, including native interpreter and deployed runs with an empty executable search path. The generic subprocess effect describes the request to the host. HTTP protocol behavior, SQLite semantics and the regex engine are covered by executable tests. [Client checks](../tools/verify/os/services.risp)

The native service boundary uses SQLite-owned column storage within the current result row and keeps input bindings live until statement finalization. libcurl's synchronous callbacks write into buffers owned by the current request. These bindings are outside the Lean source-to-target simulation. [Native services](../services/src/lib.rs) · [SQLite binding contract](https://sqlite.org/c3ref/bind_blob.html) · [libcurl callback contract](https://curl.se/libcurl/c/CURLOPT_WRITEFUNCTION.html)
