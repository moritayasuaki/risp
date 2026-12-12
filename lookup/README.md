# Risp typed lookup

An executable two-file example for the proposed module and variant extension to Risp Draft 0.9. It looks up an unsigned word by symbol and distinguishes a stored zero from a missing key. File access, argument parsing and printing belong to the host.

## Verify from the checkout

Run `cargo tasks verify-models` from the repository root. The [risp driver](../tools/verify/models/lookup.risp) checks the module pair against the C11 oracle and source-linked Lean definitions. It also compares emitted Rust calls and runs rejection controls. The Python commands below are optional historical reference tools.

## Try the example

From this directory, use Python 3.10 or later. The portable runner checks the two Risp source files and compares the interpreter’s answer with compiled Python execution on every call.

```sh
python3 tools/reference.py pear apple=12 pear=0 pear=17
# (found 0)
python3 tools/reference.py pear apple=12
# (missing)
python3 tools/reference.py pear apple=12 --fallback 9
# 9
```

To try a source edit, copy `examples/` to a separate directory and pass `--modules DIR`. For example, delete the `(missing () fallback)` arm in that copy of `app.risp`. The checker must reject the module before it searches the table. Each module can use its own private `walk`. The two helpers have different types and behavior. See the [profile specification](risp-typed-lookup-spec.md).

## Run the Rust implementation

The proposed Rust 2021 crate uses the standard library. Run these commands from the `lookup/` directory on a machine with Rust and Cargo.

```sh
cargo test
cargo run -- check
cargo run -- eval pear apple=12 pear=0
cargo run -- eval pear apple=12 --fallback 9
cargo run -- emit pear apple=12 pear=0 > lookup.rs
rustc --edition=2021 lookup.rs -o lookup
./lookup
```

The final two lines compile and run the emitted program for the supplied request. Both the Rust interpreter and the generated executable should return `(found 0)` for the displayed hit. The Rust runner discovers all `.risp` files in `examples/` by default. Pass `--modules DIR` before `check`, `eval` or `emit` to choose another directory.

## Verification

```sh
python3 verify.py
python3 verify.py --require-all
```

The first command runs the portable and native C11 tests with Python and a local `cc`. It also runs the induction checks when `z3` or `libz3` is installed, the Rust tests when `rustc` is available, and the Lean proofs when `lean` is available. The second command fails if any of those checks were skipped.

To run the induction obligations and their mutation tests alone, use `python3 tools/check_lookup_induction.py`. To check the Lean file alone, use `lean lean/Lookup.lean` with Lean 4 and its `Std` library.

| Part | File or directory | Verification for this release |
|---|---|---|
| Library and client | `examples/catalog.risp`, `examples/app.risp` | 22 calls agreed with their expected answers in the independent interpreter, compiled Python and native C11. Covers present zero, missing keys, duplicates, malformed rows and improper tails. |
| Resolver, nominal types and checker | `src/front.rs`, `src/model.rs` | The portable oracle passed 13 negative cases and both source file orders. The Rust checker passed its lexer, branch ownership and nominal type tests. |
| Rust interpreter and compiler | `src/eval.rs`, `src/emit.rs`, [host tests](src/host_tests.rs) | For 84 datum inputs, both source-file orders produced the expected result at each of the three public functions (504 interpreted calls). All 252 distinct calls also ran as emitted Safe Rust. Cases include malformed rows, improper tails, duplicate zero and fallback. Six invalid requests produced `InterfaceError` during both invocation and emission. |
| Portable and native conformance | `tools/reference.py`, `tools/native_check.py` | Executed using Python and a C11 compiler. Three additional host fallback cases and eight malformed inputs passed. |
| Structural induction in Z3 | `tools/lookup_induction.smt2`, `tools/check_lookup_induction.py` | Six counterexample queries returned `unsat`. They cover all finite well-formed tables by structural induction, plus the two constructor and duplicate-key claims. Three deliberately altered lookup definitions each gave a `sat` counterexample. |
| Lean functional specification | `lean/Lookup.lean` | Lean checked the four list theorems, a host table encoding round trip, and both public functions on all finite datums. The gate compares their Lean definitions and private helpers with the independently resolved source trees. |

The Rust interpreter has a call-depth budget of 128 and the source readers cap list nesting at 128 levels. These are implementation limits. The native C11 comparison is a test backend for the checked reference representation. A successful C11 run provides evidence for the specified feature and its fixtures. The native gate ran with rustc 1.98.1, Cargo 1.98.1 and Lean 4.32.1. The Lean axiom reports contain only propext, Quot.sound and Classical.choice.
