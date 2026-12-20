# Run a script with explicit file permissions

Use `risp restricted` to run a script with exact grants for reading and replacing UTF-8 files. Use `risp build-restricted` to produce an executable that enforces the same policy every time it runs. The process that starts the program supplies the grants. Everything after `--` is an ordinary script argument.

## Try the CSV converter

From the checkout, build risp and run this example in a fresh directory.

```sh
cargo build --locked --offline -p risp-interpreter
repo=$PWD
risp="$repo/target/debug/risp"
script="$repo/examples/csv-to-json.risp"
work=$(mktemp -d)
(
  cd "$work" || exit 1
  printf '%s\n' 'name,note' 'Ada,"one,two"' > sales.csv
  printf '%s' 'keep this file' > sibling.json
  "$risp" restricted "$script" --read sales.csv --write-once report.json --stderr -- sales.csv report.json
  cat report.json
  "$risp" build-restricted "$script" -o converter
  ./converter --read sales.csv --write-once report.json --stderr -- sales.csv report.json
  ./converter --json --read sales.csv --write-once report.json --stderr -- sales.csv sibling.json
  cat sibling.json
)
```

The first output is `[["name","note"],["Ada","one,two"]]`. The last conversion exits 1. Its JSON diagnostic identifies the attempted write in the embedded `std/json` module. The final file still contains `keep this file`. The two output arguments differ by only a filename, and the two invocations have the same static effect row. [Converter](../examples/csv-to-json.risp) · [Effect rows](risp-host-io.md)

## Grants and ownership

- Each `--read FILE` grants repeated reads of one regular file. Each `--write FILE` allows atomic replacement of one regular file or creation of that exact filename. Use both flags to read and write the same file. The caller and guest must use the same spelling, including any directory components.
- For a single commit, grant `--write-once FILE`. The first authorized attempt consumes the grant before the filesystem operation, including when that operation fails. A second attempt is denied even if a script reconstructs its plan or calls a different callback. Repeating the flag grants one attempt. Combining it with `--write` for the same name is an input error. Read grants are reusable.
- The runtime pins the parent directories and read handles, rejects symlinks in the supplied path, and replaces an output using a fresh, private file. Other hard links to an old output retain their bytes. Replaced files get private permissions. Use paths relative to the working directory or real absolute paths. On macOS `/tmp` is commonly an alias for `/private/tmp`.
- Add `--stderr` for guest diagnostic output. The restricted host denies other operations, including stdout, stdin, environment access, network requests and child processes. Source loading accepts the caller-selected entry file and embedded `std/` imports. The full language and its regular commands retain their ordinary host behavior.
- With `--json`, the runtime writes the first actual permission denial as a JSON object on stdout. Guest error text goes to stderr if granted. A `try-` operation can recover from a denial, so check the exit status as well as the diagnostic. Prior authorized writes can persist.

The [reviewed write example](../examples/reviewed-write.risp) prepares an owned pair containing the destination and a snapshot of the text to write. Previewing the plan can return ownership to the caller. Committing consumes it. Trying to commit the same binding twice is a static move error. A caller can deliberately prepare a new plan. Each actual write still requires a host grant, including writes from a callback.

The file backend supports macOS and Linux on x86, x86-64 and AArch64. File grants fail closed on unsupported targets. The policy covers script host operations. A script can still diverge or consume memory. The operating system, the small native library that opens and replaces directory entries, and the native toolchain remain trusted. The file-preservation guarantee concerns distinct directory entries. Two spellings that select the same entry can observe an authorized replacement. To limit an output to one write attempt, grant a single spelling of its name. [Native file operations](../grants/src/unix.rs)

## Check a property of a function

Keep an independent contract when changing the implementation. Each example below imports the proof library, stages a theorem and passes it to the native `prove` command. Run these trusted contract scripts from the repository root. The checker inspects the target program without running it.

```sh
target/debug/risp lf/contracts/write-text.risp
target/debug/risp lf/contracts/writer-factory.risp
target/debug/risp lf/contracts/file-write.risp
target/debug/risp lf/contracts/word-contract.risp
target/debug/risp lf/contracts/word-contract.risp --json lf/word-property.risp
```

Each script has a default program. Pass another file path to check a different implementation of the same public function. Put `--json` before that path for a machine-readable verdict. To inspect the generated contract without checking the program, use `--emit` alone.

The scripts use `target/debug/risp` for staging and proof checking by default. With an installed interpreter, run `RISP=risp risp lf/contracts/write-text.risp`. For a specification already in plain LF, run `risp prove PROGRAM CONTRACT.lf`.

`WritesText (file-writer save)` checks that the public `save` function issues one write request using its first argument as the path and its second as the text. The reply comes from the host. The proof rule inspects the direct function body and rejects a swapped argument, a hard-coded destination or a preceding effect. The contract itself grants no authority to perform the write. [Risp function](../lf/write-text.risp) · [Independent file contract](../lf/contracts/write-text.risp)

`LogsThenWritesCaptured (writer-factory writer)` checks an operation split across two calls. Creating the writer requests one log to stderr. If that succeeds, each invocation of the returned callback requests one write of its argument to that writer's captured path. With a `--write-once` grant the host can deny a subsequent invocation. [Factory contract](../lf/contracts/writer-factory.risp) · [LF walkthrough](risp-kernel-spec.md#prove-what-a-returned-writer-does)

Use `WritesFile` to state your own destination and contents. For example, `(WritesFile (write-target writer) (arg 0) (arg 1))` describes the captured path and the callback's text. `(by-write writer)` checks this for every path and text. You can also describe file names and contents computed with string concatenation. [Examples](../lf/contracts/file-write.risp) · [Argument numbering and supported bodies](risp-kernel-spec.md#specify-the-destination-and-contents-of-a-write)

`WordAffine (core twice-plus-one) 2 1` says the named function returns `2*x + 1` for **every** 32-bit unsigned input, with wrapping arithmetic. The proof `(by-affine twice-plus-one)` inspects the checked function body. Changing its constant from 1 to 2 invalidates the claim. This rule covers a single owned word argument, constants and addition. [Function](../lf/word-property.risp) · [Contract](../lf/contracts/word-contract.risp) · [LF specification](risp-kernel-spec.md#s23)

The host property has a separate Lean proof. In the model a denied request preserves device contents, and arbitrary continuations, including callbacks, preserve all ungranted file entries. The source-backed `checked_writer` theorem creates the existing risp writer and invokes its callback. Given stderr and destination grants and no external fault, both modeled engines write the exact UTF-8 payload and preserve every ungranted sibling. OS-level tests exercise real files, links and file replacements. [Writer source](../examples/factory-io.risp) · [Host proof](../compiler/lean/RestrictedIO.lean) · [Verification scope](verification.md#scope-of-the-safety-claims)
