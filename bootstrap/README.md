# Bootstrap risp with risp

Run this command from the repository root.

```sh
cargo tasks bootstrap
```

This builds `target/bootstrap/stage3/rispc`, a native compiler for the core of risp used to write the compiler itself. It also compiles the command and file-handling functions used in the risp editor. The [risp build script](../tools/tasks/bootstrap.risp) rebuilds all three stages on every invocation. It uses the checkout's Cargo build of the seed, Rust and the system linker. [Seed build requirements](../README.md#build-and-run)

## Try hello world

```sh
work=$(mktemp -d)
cat > "$work/hello.risp" <<'RISP'
(def main () ((name String)) Unit
  (print (string-concat "Hello, " (string-concat name "!"))))
RISP

target/bootstrap/stage3/rispc "$work/hello.risp" > "$work/hello.rs"
rustc --edition=2021 --extern risp_boot_rt=target/bootstrap/librisp_boot_rt.rlib \
  "$work/hello.rs" -o "$work/hello"
"$work/hello" world
```

The executable prints `Hello, world!`. It takes its argument directly from the command line and runs independently of the risp installation.

## How the check works

| Stage | How it is built |
| --- | --- |
| 1 | The existing risp implementation compiles the bootstrap compiler's four risp source files into a native `rispc`. |
| 2 | Stage 1 reads the same sources and writes `stage2/compiler.rs`. Rust compiles that output and links the primitive runtime to build `stage2/rispc`. |
| 3 | Stage 2 repeats the build from the risp sources, producing `stage3/compiler.rs` and `stage3/rispc`. |

Stages 1 and 2 run with an empty `PATH` while translating risp. The reader, primitive calling conventions, Rust emitter and command-line driver are ordinary risp definitions. The Rust runtime supplies values and host operations such as UTF-8 conversion and file access. [Reader](reader.risp) · [Primitive calls](ops.risp) · [Emitter](emit.risp) · [Driver](main.risp) · [Runtime](runtime.rs)

The build compares both pairs of stage 2 and stage 3 artifacts byte for byte. This establishes a fixed point for the compiler sources, target and native toolchain used in that build. The test driver separately compares compiled programs with the seed interpreter on editor actions, stdout, stderr, file contents and exit status. It also edits and recompiles a program and checks that invalid programs fail. [Build script](../tools/tasks/bootstrap.risp) · [Behavior checks](check.risp) · [Reader tests](tests/reader.risp)

To repeat the build in a fresh directory while keeping previous artifacts, run `BOOT_DIR="$(mktemp -d)" cargo tasks bootstrap`. Use `BOOT_SEED` to select a compatible risp executable and `RUSTC` for another Rust compiler.

## Supported programs

`rispc --restricted` emits a program that requires the restricted runtime. The bootstrap build produces both the runtime and its grants library. For example, from the checkout root:

```sh
work=$(mktemp -d)
boot="$PWD/target/bootstrap"
"$boot/stage3/rispc" --restricted examples/reviewed-write.risp > "$work/reviewed.rs"
rustc --edition=2021 --extern "risp_boot_restricted_rt=$boot/librisp_boot_restricted_rt.rlib" \
  -L "dependency=$boot" "$work/reviewed.rs" -o "$work/reviewed"
(cd "$work" && printf '%s' 'hello' > input && ./reviewed --read input --write output -- apply input output && cat output)
```

The caller grants access at each invocation. Denials carry the original risp file, byte offset, line and column. LF contracts and the CSV example with standard imports use the full `risp` checker and compiler. [File grants and LF proofs](../spec/restricted-scripts.md)

Pass one or more risp files to `rispc` in source order. They share a namespace and together must define one `main`. The compiler emits Rust on stdout. The Rust build checks names, types, arity and ownership in the generated program.

- Functions use `(def name () (parameters) ReturnType body)` and can call one another directly, including recursively.
- Values include `Unit`, `Bool`, `U32`, `I64`, `String`, `Bytes`, `Json`, `List`, `Map`, `Pair` and `Result`. The core supports local bindings, reassignment, conditionals, list iteration, pair fields and result handling.
- A script's `main` accepts zero or more fixed `String` parameters or one `(List String)`. It can return `Unit`, `U32`, `(Result Unit)` or `(Result U32)`.
- The installed `risp` still provides the full language, including imports, generic functions, higher-order callbacks, explicit borrows, staging and proof checking. The bootstrap's reproducibility and behavior checks apply to the self-compiling core.
- Use `risp build` for programs with linear `Cont` parameters, tail-position `resume`, and forwarding through `(invoke f k)`. [Forwarding example](../examples/continuation-forward.risp)
