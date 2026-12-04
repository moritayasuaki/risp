# Everyday files, time and child processes

### Inspect or update a file

`(file-info path)` returns the final entry’s kind, byte length and modification time as `(Pair String (Pair I64 I64))`. The time is whole seconds since the Unix epoch, rounded down. The kinds are `"file"`, `"directory"`, `"symlink"`, `"other"` and `"missing"`. A missing entry has zero length and time. A broken final symlink has kind `"symlink"`. Access and other operating system failures produce errors. Import `file-kind`, `file-size` or `file-modified` from `std/os` to read an individual field. To read several, bind the two numeric fields before consuming the kind string.

`(append-file path text)` opens the path for append and creates it when absent. It writes the exact UTF-8 string. Include `"\n"` in the text to end a log entry. An interrupted append can leave a prefix on disk.

`(replace-copy source destination)` copies a regular file’s bytes to a fresh file in a private directory on the destination filesystem, then renames it over the destination in one operation. The destination’s parent must exist. The operation rejects symlink sources. A final destination symlink or hard link is replaced as a directory entry, so other names for the old file keep their contents. An error before the rename leaves the destination entry untouched. Source and destination may name the same file. On Unix the new file inherits the source’s ordinary permission bits.

`(path-within path root)` tests inclusive containment by path components. It resolves existing symlinks, including those before a `..` component. Missing trailing components are compared by their literal names. A broken link or inaccessible ancestor raises an error. This query observes the filesystem at the time of the call. A later open or rename can encounter intervening changes.

### Create a temporary file

`(temp-file)` creates an empty, private file and returns its absolute path. On Unix the enclosing directory allows access only to its owner. The process host tracks its created files and removes remaining entries when the host is dropped, including a script exit after an unhandled error. A forcibly terminated process can leave files behind.

`with-temp-file` passes a fresh path to a callback. When the callback returns a `Result`, the helper removes the file before returning either the value or diagnostic. The callback can capture arguments from its enclosing function. This script prints the text it read back from scratch storage.

```lisp
(import "std/os" with-temp-file)

(def main () ((text String)) (Result Unit)
  (begin
    (let-ok saved
      ((inst with-temp-file String)
        (lambda ((path String)) (Result String)
          (begin
            (let-ok wrote (try-write-file (string-concat path "") text))
            (from-tagged (try-read-file path))))))
    (ok (print saved))))
```

Save the example as `scratch.risp` and run `risp scratch.risp "Hello, world!"`. A cleanup failure after a successful callback returns a diagnostic. If both the callback and cleanup report failures, the callback’s diagnostic takes precedence.

### Read the clock and bound child execution

`(unix-time)` returns the current wall-clock time as signed Unix seconds. `(sleep-ms 250)` suspends execution for 250 milliseconds and returns `Unit`. Use the clock for timestamps. The host uses a monotonic clock for child deadlines.

`(run-process-with program argv cwd overrides timeout-ms)` passes each string in `argv` as one literal argument. An empty `cwd` inherits the current directory. A `(Map String)` overrides entries in the inherited environment for this child only. The child receives closed stdin. A positive timeout bounds the wait for the direct child, in milliseconds. Zero waits without a deadline. A timeout kills and reaps the direct child and returns a host error. Descendants can continue independently. Their inherited output handles do not keep Risp waiting after the direct child exits.

The result is `(Pair U32 (Pair String String))`, containing exit status, UTF-8 stdout, and UTF-8 stderr. A nonzero child status is returned normally. Invalid UTF-8, a spawn failure or a timeout returns a diagnostic through `try-run-process-with`. The process host captures both streams in private temporary files, takes their contents when the child finishes, and removes the files.

Each operation has a recoverable `try-` form with the same inferred effect as the raising form. A `let-ok` inside a Result-valued block binds the successful value or returns the diagnostic. The row of `with-temp-file` includes `temp-file`, `remove-file` and the callback’s effects. [Result handling](results.md) · [Host I/O conventions](risp-host-io.md)
