# Binary data and process pipelines

`Bytes` is an owned, packed buffer. Every byte value, including NUL and invalid UTF-8, round-trips through files, standard streams, pipelines and portable calls. The portable spelling is `(bytes "00ff80")`. An empty buffer is `(bytes "")`. Hex input accepts either case, and output uses lowercase.

## Construct and inspect a buffer

| Operation | Result |
| --- | --- |
| `(bytes-from-utf8 text)`, `(bytes-to-utf8 b)` | Encode a string, or validate and decode bytes. Decoding returns a checked String. |
| `(bytes-from-hex text)`, `(bytes-to-hex b)` | Parse pairs of hex digits into checked Bytes, or encode bytes as text. |
| `(bytes-from-list words)`, `(bytes-to-list b)` | Pack a `(List U32)` or unpack bytes. Packing returns checked Bytes and rejects any word above 255. |
| `(bytes-len b)` | The length as an `I64`. |
| `(bytes-at b +2)` | The zero-based byte at that signed index, as a checked U32. |
| `(bytes-slice b +1 +4)` | Checked Bytes for the half-open interval [1, 4). A valid empty interval succeeds. Negative, reversed and out-of-range bounds fail. |
| `(bytes-concat first second)` | Concatenate buffers. This consumes the first operand so its allocation can be reused. |

A checked operation returns `(Pair Bool (Pair T String))`. These results work with `let-ok` inside a function returning `(Result T)`. The following function prefixes a payload with the byte 0xff.

```lisp
(def frame () ((payload Bytes)) (Result Bytes)
  (begin (let-ok marker (bytes-from-hex "ff"))
         (result-ok (bytes-concat marker payload))))
```

## Files and standard streams

- `(read-file-bytes path)` returns the whole file as Bytes. `(write-file-bytes path b)` creates or truncates the file and writes the exact bytes.
- `(read-stdin-bytes max)` reads a single chunk of at most the supplied positive U32 count. A short nonempty read is ordinary data. An empty buffer indicates EOF. The process host caps each individual read at 64 KiB.
- `(write-stdout-bytes b)` and `(write-stderr-bytes b)` write and flush those bytes. They append no newline.

A host failure stops the current execution. Add the `try-` prefix to obtain the error in the checked result and continue. A failed write may leave a prefix on its destination. Each operation has its own inferred effect, shared with its `try-` spelling. Embedders implement the corresponding `HostIo` methods to supply other streams or files.

## Connect running programs

Each command is a nonempty `(List String)` beginning with the executable, followed by its literal arguments. A pipeline contains one or more such commands. Paths and arguments containing spaces, quotes or shell punctuation pass through as single values. The OS selects executables from the current path. NUL in a command or argument fails validation.

```lisp
(run-pipeline
  (list (List String) (list String "gzip" "-c") (list String "base64"))
  source destination)
```

This connects the compressed output from gzip directly to base64. Both processes run concurrently. On success the result is a `(List U32)` of exit statuses in command order. A child that exits nonzero still has a status. A Unix child terminated by a signal has status 128 plus the signal number. Start, redirection and collection failures produce a host error.

| Form | First stage stdin | Last stage stdout | Success result |
| --- | --- | --- | --- |
| `(run-pipeline commands input-path output-path)` | File, or inherited standard input when the path is empty | File, or inherited standard output when the path is empty | `(List U32)` |
| `(pipeline-bytes commands input)` | The supplied Bytes, then EOF | Collected as Bytes | `(Pair (List U32) Bytes)` |

In both forms every stage inherits standard error. Intermediate output travels through bounded OS pipes. The file form streams the endpoints too. The buffer form writes input and drains output concurrently and must hold the final output in memory. A stage may stop reading early. The parent closes unused pipe ends, waits for every directly started child, and kills and reaps already started children on setup failure. The caller sees completed writes even when a later stage fails. Opening an output file can truncate it before a spawn failure. When both endpoints are file paths, the process host rejects paths referring to the same file on Unix and Windows. When an entry can hand standard input to a pipeline, Risp reads only the requested bytes or line. The first child then inherits the remaining input at its current position.

`try-run-pipeline` and `try-pipeline-bytes` return checked results. Their rows are `run-pipeline` and `pipeline-bytes`, respectively, and describe the complete host operation including its endpoints and children. Add effects from any argument expressions as usual. [Runnable file pipeline](../examples/binary-pipeline.risp)

## Verification

For the binary I/O fragment, Lean checks the actual emitted Rust module or entry wrapper. The compiler proof compares each lowered host method with the source request, including checked errors, outcomes, locations and subsequent calls. For the same host replies and starting state, both executions have equal observations. Rows bound the requests, including through indirect calls and captured callbacks. The virtual filesystem proves that raw files read back the exact bytes written and that a failed write can retain the specified prefix. Virtual scenarios can prescribe short stdin reads and supply pipeline exit statuses, captured bytes, committed file edits and stream effects, including effects that precede a failure. OS scheduling, command implementations and the pure byte conversion routines are checked through executable tests. [Host laws](../kernel/lean/HostEffects.lean) · [Source and target semantics](../compiler/lean/IOCompiler.lean) · [Artifact checker](../compiler/lean/IOArtifact.lean)

The release check runs a producer that waits for its consumer before continuing, transfers two MiB including invalid UTF-8, checks both exit codes and raw stderr, and exercises early consumer exit and failure to start a later process. It checks both file endpoints and in-memory capture. [Conformance tests](../tools/verify/os/binary.risp)
