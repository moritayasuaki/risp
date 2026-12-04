# Results and inferred bindings

Use `(Result T)` for an operation that returns a value of type `T` or a diagnostic string. A script can return that result directly.

```lisp
(def main () ((source String) (dest String)) (Result Unit)
  (begin
    (let-ok text (try-read-file source))
    (let message (string-concat text "\n"))
    (from-tagged (try-write-file dest message))))
```

A read failure skips the write and returns the read diagnostic. A write failure returns its own diagnostic. A script entry returning `(Result Unit)` exits zero on success. For `(Result U32)`, the low eight bits of the successful payload supply the exit status. Either entry prints the diagnostic followed by LF to stderr and exits 1 on failure. This diagnostic belongs to the command-line wrapper. The `effects` command reports the effects of evaluating the Risp function body.

## Construct and use a result

| Form | Meaning |
| --- | --- |
| `(ok expression)` | Evaluate the expression and store its value in the success case. Its type determines `T`. |
| `(err T message)` | Evaluate the String message and construct a failure of type `(Result T)`. |
| `(match-result r (ok x yes) (err message no))` | Evaluate and consume `r` once. Bind the success payload to `x` or the diagnostic to `message`. Evaluate the selected arm. Both arms must have the same result type. |
| `(let-ok x r)` | Inside a `begin`, evaluate and consume `r`. Bind its success payload for the rest of the block. On failure return the diagnostic immediately from that block. The block's last expression must have a Result type. |
| `(from-tagged expression)` | Convert `(Pair Bool (Pair T String))` to `(Result T)`. Both `match-result` and `let-ok` perform this conversion automatically. |
| `(from-checked expression message)` | Convert a simpler `(Pair Bool T)` such as the value of `parse-i64` or `date-parse`. Both operands evaluate once, from left to right. A false flag selects the supplied diagnostic. |

The long constructor names `result-ok` and `result-err` work in any module. A module that already declares or imports an ordinary function named `ok` or `err` keeps that function under its original name. Result values are owned. The success payload can be any type, including a generic type or a captured callback. A failure stores its diagnostic alone. Portable calls exchange values such as `(ok (word 3))` and `(err (string "unavailable"))`.

Each `let-ok` exits its **nearest enclosing `begin`**. An enclosing block can inspect a nested block's result and recover from it. Earlier host effects remain visible. Host failures from ordinary raising operations, such as `read-file`, still follow their own error channel. Use `try-read-file` to handle the diagnostic in Risp. [Runnable date conversion](../examples/shift-date.risp) · [SQLite script with propagation](../examples/record-note.risp)

## Infer local types

`(let name expression)` introduces an immutable owner. `(let-mut name expression)` introduces a mutable owner. Both infer the type from the initializer. The explicitly annotated versions remain available and check the annotation. In the REPL a top-level `(let name expression)` evaluates the expression once and retains the resulting portable value.

```lisp
(def successor () ((input String)) (Result I64)
  (begin
    (let-ok n (from-checked (parse-i64 input) "expected a signed integer"))
    (let-mut total n)
    (assign-root total (i64-add total +1))
    (ok total)))
```

## Verification

Lean proves that skipping pending interpreter steps on a diagnostic and taking the compiled block's early exit yield identical ordered host observations, return values and final host state. The theorem applies to any finite list of bindings whose operands have the same effect-tree semantics in both engines. Given row bounds for the operands and tail, all observed operations lie in that row. Tests check the Rust implementations, portable transport, callback rows, cleanup paths, inferred locals and the independent Rust comparison image. [Block semantics and proofs](../compiler/lean/IOResultBlock.lean) · [Interpreter and native tests](../interpreter/tests/results.rs)
