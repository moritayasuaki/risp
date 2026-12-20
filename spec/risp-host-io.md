# Strings and host I/O

A Risp function can write a line directly to stdout. Save this definition in a source file and invoke the public name `hello`.

```lisp
(def hello () () Unit
  (print "Hello, world!"))
```

```sh
cargo run --quiet --locked --offline -p risp-interpreter -- run examples/hello-world.risp hello
```

This writes `Hello, world!` followed by a newline. The interpreter and emitted native executable use the same stream and file operations. [Greeting source](../examples/hello-world.risp) · [Native compilation instructions](../compiler/README.md#programs-with-strings-and-io)

Raw byte buffers, binary file and standard-stream I/O, and multi-process pipelines have their own reference with the inferred rows, error behavior and verification boundary. [Binary I/O and pipelines](binary-pipelines.md)

## Strings

A double-quoted literal evaluates to an owned `String`. It can contain UTF-8 text, punctuation, spaces, parentheses and semicolons. Use `\"`, `\\`, `\n`, `\r`, `\t` or `\u{1f600}` for an escaped character. A Unicode escape takes one to six hexadecimal digits and must denote a Unicode scalar value. Control characters must be escaped in program text. Identifiers and the source outside string literals follow the existing ASCII grammar. Diagnostics and source origins use byte offsets.

Strings obey the ownership rules for non-`Copy` values. Passing a local string to `print` moves it. Symbols and quoted datums keep their existing types. A portable string argument is a tagged value such as `'(string "Hello, world!")'` at the shell. An ordinary function returning that string produces the tagged encoding. [String codec and proofs](../kernel/lean/StringLiterals.lean)

## Host operations

| Expression | Result | Behavior |
|---|---|---|
| `(print text)` | `Unit` | Write the UTF-8 text and one newline to stdout, then flush. |
| `(eprint text)` | `Unit` | Write the UTF-8 text and one newline to stderr, then flush. |
| `(read-line)` | `String` | Read a line from stdin. Strip the final LF and a preceding CR. A final unterminated line is valid. EOF raises `HostError`. |
| `(next-line)` | `(Pair Bool String)` | Read with the same line rules. A blank line gives true and the empty string. EOF gives false and the empty string. |
| `(read-file path)` | `String` | Read the complete file as UTF-8 and preserve its line endings. |
| `(write-file path text)` | `Unit` | Create or truncate the file and write the exact UTF-8 bytes. The caller supplies any desired newline. |
| `(signal-pending)` | `Bool` | Poll and clear the host’s interrupt notification. A configured source is required. |
| `(list-dir path)` | `(List String)` | List immediate entry names, sorted. Non-UTF-8 names raise a host error. |
| `(env-get key)` | `(Pair Bool String)` | Look up a variable. A set empty value gives `(#t, "")` and an absent key gives `(#f, "")`. |
| `(run-process executable args)` | `(Pair U32 (Pair String String))` | Run the executable with a list of literal arguments, closed stdin, and captured UTF-8 stdout and stderr. The first field is the child exit status. On Unix, signal termination yields 128 plus the signal number. |
| `(copy-file source destination)` | `Unit` | Copy the bytes of a regular file, creating or overwriting the destination. Both path operands follow file symlinks. |
| `(rename-path source destination)` | `Unit` | Rename or move a file, symlink or directory. Replacement and cross-filesystem behavior follow the host's rename operation. |
| `(remove-file path)` | `Unit` | Unlink a file, or the symlink itself. A missing path reports a host error. |
| `(make-dir path)` | `Unit` | Create the directory and missing parents. An existing directory succeeds. |
| `(remove-dir path)` | `Unit` | Remove one empty directory. A nonempty directory reports a host error. |
| `(glob base pattern)` | `(List String)` | Search for relative paths matching a component pattern and return sorted, unique names. |

Prefix any of these host operations with `try-` to receive `(Pair Bool (Pair T String))` for its usual result type `T`. Success carries the value and an empty diagnostic. Failure carries a default value and a diagnostic. A failed operation can still consume input or write part of a file. The inferred row contains the underlying operation in both forms. A child returning a nonzero status is a successful `run-process` request. Spawn and decoding failures can be handled with `try-run-process`.

All text and path operands have type `String`. A `begin` block accepts the Unit-valued filesystem mutations in statement position, along with `print`, `eprint` and `write-file`. Process-host paths are relative to the working directory unless absolute. OS errors and invalid UTF-8 input produce `HostError` and the CLI exits nonzero. Effects occur in evaluation order. A later error or step limit leaves earlier writes in effect. A step budget counts interpreter work. A stream read can wait for external input.

With stdin connected to a pipe, `echo` copies lines through normal EOF. This example also provides `warn`, `save-line` and `show-file`. Use a source file when the program itself needs stdin. Passing `-` as the source consumes stdin for program text. [Text I/O examples](../examples/text-io.risp)

```sh
printf 'first\n\nlast' | target/debug/risp run examples/text-io.risp echo
target/debug/risp run examples/text-io.risp warn '(string "Check the input")'
```

## Filesystem behavior

`copy-file` takes the exact destination filename and requires its parent directory to exist. It preserves arbitrary bytes and leaves metadata such as timestamps and permissions to the host. On Unix, the runtime compares the opened file identities before truncating the destination, including when two paths are hard links to the same inode. On Windows it holds the source open with sharing that excludes a writer. A failure after destination creation or truncation can leave a partial copy. A failing `make-dir` can leave already-created parents. The corresponding `try-` forms expose the diagnostic and preserve these effects. [Runtime](../kernel/src/host_io.rs) · [Host model](../kernel/lean/HostEffects.lean)

`glob` searches beneath its explicit base directory. The pattern is relative and uses `/` between components. `*` matches any number of Unicode characters within a name and `?` matches one. Classes accept characters, ranges such as `[0-9]`, and negation such as `[!0-9]`. To match a literal metacharacter, use a class such as `[*]` or `[[]`. A whole component `**` matches zero or more visible path components. A dot-prefixed name requires a pattern component beginning with a literal dot. The root itself is omitted. Matching file, directory, and symlink names are returned with `/` separators. Traversal descends into real directories and leaves child directory symlinks unexpanded.

An unmatched pattern returns an empty list. Invalid patterns (including absolute patterns, empty components, `..`, malformed classes and reversed ranges), an unreadable base, or an error reading a traversed directory produce a host error. Current-directory components such as the leading `./` are accepted. The explicit base can be absolute. [Selector specification](../kernel/lean/PathGlob.lean) · [Pattern matcher and traversal](../kernel/src/path_glob.rs)

## Interrupt and shutdown signals

`risp run FILE NAME --trap-int` installs a process-wide handler for SIGINT on Linux and macOS, or the console Ctrl-C event on Windows. On Linux and macOS, `--trap-term` installs a handler for SIGTERM. Either flag may be used on its own, or both together. Both handlers record the same pending shutdown notification. Risp consumes it at the next `signal-pending` call. Multiple deliveries before a poll coalesce. The standard process behavior applies to other signals. Without either flag, the CLI keeps its inherited interrupt behavior and polling an unconfigured host returns `HostError`.

```sh
target/debug/risp run examples/interrupt.risp interrupt --trap-int
```

Press Ctrl-C after the program prints its prompt, then press Enter. The example reads the line and reports the pending interrupt. Standalone native executables can link the same optional adapter. [Interrupt example](../examples/interrupt.risp) · [Native signal build](../compiler/README.md#programs-with-strings-and-io)

## Embedding and evidence

The Rust API exposes `Ready::invoke_with_host` and `HostIo` for supplying application-owned streams, file access and an interrupt source. The default process host uses the process’s own streams and filesystem permissions. Preparation performs no program I/O. A staged template can generate runtime effects. Build-time generators and LF proof replay cannot perform them. The checker conservatively follows direct calls and potentially reachable function pointers before admitting a function for replay.

## Checked I/O behavior

For the checked higher-order fragment, Lean proves equality of the ordered interaction between an invocation and its host. Each event identifies the operation, payload, source byte offset and reply. A reply can be a value or an error. An ordinary host operation stops on a host error and retains the state the failing operation returned. A recoverable operation returns that error to the script and execution can continue from the same state. The proof also compares every finite observable prefix of a recursive run. For a validated ordinary CLI invocation, the wrapper theorem extends agreement to the exit status, encoded return or diagnostic, and final stdout and stderr, including a failed final stream write. [Compiler theorem](../compiler/lean/IOCompiler.lean) · [Trace and termination theorems](../compiler/lean/IOObservations.lean) · [Wrapper theorem](../compiler/lean/IOArtifact.lean)

The concrete host starts with byte contents for stdin, stdout, stderr and files, a signal latch, and a schedule of external events. For example, delivery between the first and second poll makes only the second poll see the signal. Deliveries from SIGINT and SIGTERM before the same poll coalesce. A fault can commit a byte prefix of a write, including one that ends inside a UTF-8 character. For directories, environment lookups and subprocesses, the world supplies the directory entries, variables and child behavior. The child can create, overwrite or delete files. Matching initial worlds, external schedules and child behavior give equal output bytes, remaining input, file contents for every path, and pending signals. Two distinct host implementations can also be compared if each matching request returns the same reply and preserves the relation between their states. [Host laws](../kernel/lean/HostEffects.lean) · [Equivalence for related hosts](../compiler/lean/IORefinement.lean)

The type checker infers a **may-effect row** without source annotations. A row can contain primitive operations and variables. In `(read-line (row 0))`, the variable stands for the effects of invoking the callback in the first argument. Indices start at zero and count all arguments. If an argument is a pair, one variable covers the callbacks in either field. Passing a callback does not itself run it. Evaluating the expression that produces it can still perform I/O.

Direct calls and an `invoke` with a known function item or lambda substitute the actual arguments’ rows into the callee’s rows. An indirect call through a parameter consumes one invocation. Its result carries the rows for the remaining invocations. A branch joins the alternatives at each stage. This works through forwarding, pairs and recursion. Bounds can be conservative when several targets are possible or when a returned function will receive callbacks that are only chosen later. The host ABI and LF replay use the conservative closed-module analysis. [Staged inference](../compiler/lean/IOFactoryRows.lean) · [Rust implementation](../kernel/src/effect_scheme.rs)

Lean proves the bound for **every substitution** in which the supplied rows cover the actual callbacks. This includes both engines, host errors, and finite prefixes of executions that never return. An open invocation of the model supplies module function pointers and their bounds. A checked standalone entry receives portable values, so the artifact theorem discharges this premise automatically. The existing equality proof compares the complete ordered report, including final stream and file bytes. [Soundness under substitution](../compiler/lean/IOPolySound.lean) · [Standalone artifact theorem](../compiler/lean/IORefinement.lean)

### Callbacks that return callbacks

`risp effects FILE NAME` reports stage 0, the effects of calling `NAME`. With `--stage 1` it reports the effects of invoking a callback in that call’s result. Stage 2 follows the next returned callback, and so on for as many invocations as the return type allows. A positive stage describes one invocation with its arguments already available. An enclosing Risp expression also accounts for computing the callee and evaluating the arguments. Dropping a returned callback skips its invocation.

The row variable `(row I)` denotes calling a callback in formal argument `I`. The variable `(row I K)`, with positive `K`, denotes calling a callback obtained after `K` such calls. In the example, `acquire` calls the factory passed as argument zero. The concrete factory, `writer`, logs to stderr and returns a function that writes to a file. [Example](../examples/factory-io.risp)

| Entry | Stage 0 | Stage 1 |
| --- | --- | --- |
| `acquire` | `((row 0))` | `((row 0 1))` |
| `writer` | `(eprint)` | `(write-file)` |

Lean proves both stage bounds for the same execution. If the factory returns a callback, the theorem for its invocation starts from the factory’s final host state. It compares the interpreter’s and compiled program’s requests, bytes written, file effects, result or error, and subsequent host state. A failed factory still has a stage-0 trace. Only a successful result supplies a callback for the next stage. [Staged soundness](../compiler/lean/IOFactorySound.lean) · [Checked example rows](../examples/FactoryIO.lean)

### Capturing a factory argument

```lisp
(def writer () ((path String)) (Fn (String) Unit)
  (begin (eprint "opening")
         (lambda ((text String)) Unit (write-file path text))))
```

Creating the lambda stores the current value of each free immutable binding in its environment. Capturing an affine binding such as `path` moves the whole owner into the environment at creation. Each invocation receives the saved values and fresh ordinary arguments. The closure can be invoked repeatedly, and multiple instances of the same lambda retain their own values. Lambda parameters and subsequent local bindings shadow outer names. Mutable bindings and reference handles cannot be captured. [Executable example](../examples/factory-io.risp)

The factory’s creation row is `(eprint)`. Its invocation row is `(write-file)`. The example proof gives the exact file path and payload for every pair of strings. If a captured value is itself a callback, its own row variable enters the invocation row when the body calls it. For example, `(lambda () Unit (invoke cb text))` inside a factory with parameters `cb` and `text` has an empty creation row and invocation row `((row 0))`. The proof carries the actual returned closure and its environment into the next call from the preceding host state. [Example theorems](../examples/FactoryIO.lean) · [Staged proof](../compiler/lean/IOFactorySound.lean)

To prove which argument supplies the filename and which supplies the contents, run `RISP=risp risp lf/contracts/writer-factory.risp`. Swapping `path` and `text` in the callback preserves both effect rows but makes this proof fail. [LF contract](../lf/contracts/writer-factory.risp) · [Lean proof](../lf/LFWriterFactory.lean)

### Linear continuations

A named function or a reusable lambda can receive a final immutable parameter `(k (Cont A R))`. Its result type must be `R`. A caller supplies a fresh unary continuation literal or forwards its own continuation in a tail call. In this example either branch delivers a string to the caller.

```lisp
(def deliver () ((interrupted Bool) (k (Cont String Unit))) Unit
  (if interrupted
      (resume k "interrupted")
      (resume k (read-line))))

(def main () ((path String)) Unit
  (deliver #f (cont ((text String)) Unit (write-file path text))))
```

`resume` evaluates its argument first, records the resumption, and calls the continuation body with its captured values and the argument. In this example a failed read leaves the continuation unresumed. If the callback's file write fails, the resumption has already happened. The interpreter and native target assign fresh identities in allocation order within each entry invocation. Host trace observers can record `Create` and `Resume` alongside I/O. These events produce no output on the script's streams.

Every normal branch must either resume the owned continuation or transfer it as the final argument of a direct or indirect tail call. Tail position extends through the last expression of a block and the result arms of conditionals and matches. A continuation cannot be copied, stored in a pair or list, returned, or captured by a reusable closure. Returning an `err` value counts as normal completion. Use an explicit `match-result` when a tail block's `let-ok` could otherwise return before a resumption. A continuation body can capture ordinary immutable values such as `path`.

The effect row of `deliver` is `(read-line (row 1))`. The type of `k` separately checks how many times control can be transferred. The [worked example](../examples/continuation-io.risp) also polls for a signal and forwards its continuation to a helper.

An ordinary `Fn` may be passed to another function, returned by a factory, and invoked repeatedly while the caller owns a `Cont`. An indirect call evaluates its callee first, then its arguments from left to right. In `(resume k (invoke f text))`, all I/O and resumptions performed by `f` precede the resumption of `k`. If `f` fails, the outer resumption never happens. [Higher-order example](../examples/continuation-callbacks.risp)

```lisp
(def relay () ((f (Fn ((Cont Unit Unit)) Unit)) (k (Cont Unit Unit))) Unit
  (invoke f k))
```

Here `f` is reusable. Each call to it takes ownership of its final argument. Forwarding `k` preserves its identity and emits no control event. The selected function can resume `k` or forward it again. The inferred row for `relay` is `((row 0) (row 1))`, allowing effects of both `f` and the continuation body. In the runnable example, a signal selects a named stdin reader or a closure that captures a file path. Both deliver text to the same waiting writer, and `main` has the row `(read-line read-file write-file signal-pending)`. [Runnable example](../examples/continuation-forward.risp)

The payload and the answer may also be independent type parameters. This definition is checked once under two unbounded parameters.

```lisp
(def relay ((A) (R)) ((f (Fn ((Cont A R)) R)) (k (Cont A R))) R
  (invoke f k))
```

`A` is the value passed to `resume`. The waiting callback produces the answer `R`. Use `((inst relay String U32) reader k)` for a direct call or `(fn-val relay U32 String)` to obtain a function value at another instance. In a generic caller, its own type parameters can appear in those positions. A type parameter with a `Copy` bound may be used more than once. A bare `Cont` is an owned parameter and cannot be substituted for an ordinary data type variable. [Generic relay](../examples/continuation-poly-relay.risp) · [Runnable example](../examples/polymorphic-cps.risp)

### Specializing a single callback

In the signal example, `destination` returns either a file writer or a lambda that prints. Its own row is empty. In the specialization example, two callers pass known destinations to the same `send-line` definition. [Signal example](../examples/callback-io.risp) · [Specialization example](../examples/callback-rows.risp)

```sh
target/debug/risp effects examples/callback-io.risp destination
# ()
target/debug/risp effects examples/callback-rows.risp send-line
# (read-line (row 0))
target/debug/risp effects examples/callback-rows.risp send-stdout
# (print read-line)
target/debug/risp effects examples/callback-rows.risp send-file
# (read-line write-file)
.lake/build/bin/ioCheck row examples/callback-rows.risp send-line '(read-line (row 0))'
# verified
```

The I/O artifact checker accepts monomorphic functions with immutable owned parameters and locals, `Unit`, `Bool`, `U32`, `I64`, `String`, `Bytes`, lists of words or strings, lists of command argument lists, `(Map String)`, pairs, function types, function items, computed indirect calls and lambdas with owned captures. Checked scalar operations include signed `i64-ge`, word addition, zero tests, decimal formatting, and string equality, concatenation and containment. It supports recursive and mutually recursive calls and validates the entire Rust module or standalone wrapper against the original Risp bytes, including native function signatures and the code that saves and passes each captured value. The proofs interpret the accepted target constructs. The host adapter, rustc, OS and platform signal delivery are exercised separately. For the concrete filesystem, each path denotes an independent file. Directory replies incorporate recorded file creations and deletions. Alias resolution, external writers and races require corresponding behavior from both hosts for the same-state conclusion. [Example source](../examples/callback-io.risp) · [Example contract](../examples/CallbackIO.lean) · [Run the checker](../compiler/README.md#checking-an-io-translation)


### Script entry and iteration

`ioCheck script source.risp generated.rs` validates the runtime-argv wrapper against the source, including the low-byte status for a `U32` result. The script theorem compares argument-decoding errors, status and host state for arbitrary argument bytes. A direct tail call in a supported I/O function reuses its native frame. Lean proves that each restart evaluates the new arguments in the same order and preserves the entire request tree. [Script contract](../compiler/lean/IOArtifact.lean) · [Loop equivalence](../compiler/lean/IOTailLoop.lean)

The log-filter theorem covers all finite inputs ending in normal EOF. It identifies the exact sequence of matching lines on stdout and the wrapped count on stderr, including their final newline. For lists of callbacks, the iteration theorem separates the effects of evaluating the list from the effects of invoking each element, including a captured callback. Failure preserves all earlier effects. [Filter proof](../examples/LogFilter.lean) · [Callback iteration](../compiler/lean/IOForEach.lean)
See [Everyday files, time and child processes](everyday-os.md) for metadata, atomic replacement, temporary files, clocks and child deadlines.
