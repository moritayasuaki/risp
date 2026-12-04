# Risp

## Standard library specification • Draft 0.9

The standard library starts with three procedures from the worked borrowing example. They inspect Lisp data and construct a one-element list. The argument and result types below are the public contracts.

<a id="s24"></a>

### 24. Standard library procedures

The scripting profile also embeds `std/cli` for declarative command-line options, `std/json`, `std/csv`, `std/date`, `std/http` and `std/sqlite`. Ordinary modules import these by name. Date arithmetic and argument parsing are pure, file helpers expose their file effects, and HTTP and SQLite expose `run-process`. [Script library guide](scripting.md#data-processing-and-project-tools) · [Command-line options](cli.md)

| Name | Risp formals | Result | Contract |
|---|---|---|---|
| `is-cons` | `((shared r Datum))` | `Bool` | Inspect the outer tag. Return `#t` for a cons and `#f` for every other tag. |
| `spine` | `((shared r Datum))` | `U32` | Count cons cells reached by repeatedly following the tail. Return the count modulo 2³². A nil or any other atom ends the traversal. |
| `singleton-symbol` | `((s Symbol))` | `Datum` | Return an owned proper list with one element, the symbol whose spelling is `s`. |

#### Bringing the procedures into a program

The reference library consists of the three ordinary definitions below. To use the complete library in a plain source file, include the definitions once among the top-level items. In a staged module they belong in `base`. Risp resolves the combined module by the usual global-name rules. Two definitions with the same global name give `FrontError`. A program can use these functions in either setting through normal direct calls. In a staged program a final-phase template can call the library through its base signatures. The interpreter exposes linked ordinary definitions through the module’s public map. [Kernel §3](risp-kernel-spec.md#s3) · [Kernel §13](risp-kernel-spec.md#s13) · [Interpreter §19](risp-interpreter-spec.md#s19)

#### Reference definitions

```lisp
(def is-cons () ((shared r Datum)) Bool
  (match-ref r
    (nil #f) (bool (b) #f) (num (n) #f) (sym (s) #f)
    (cons (h t) #t)))

(def spine () ((shared r Datum)) U32
  (match-ref r
    (nil 0) (bool (b) 0) (num (n) 0) (sym (s) 0)
    (cons (h t) (add 1 (spine (reborrow t))))))

(def singleton-symbol () ((s Symbol)) Datum
  (cons (symbol->datum s) (quote ())))
```

A caller with an owned `xs : Datum` can write `(spine (share xs))` and then move `xs` after the call. A caller with a shared handle `r` forwards it as `(spine (reborrow r))`. Both inspection functions preserve the tree and its ownership tokens. In the recursive call, the child handle `t` is protected for the duration of the call. The symbol argument to `singleton-symbol` is `Copy`. Each call constructs a fresh owned datum tree. [Kernel §5.1](risp-kernel-spec.md#s5-1)

#### Observations

| Source expression | Result |
|---|---|
| `(begin (let xs Datum (quote ())) (is-cons (share xs)))` | `#f` |
| `(begin (let xs Datum (cons (quote a) (quote tail))) (spine (share xs)))` | `1` |
| `(begin (let xs Datum (quote ((a b) c))) (spine (share xs)))` | `2` |
| `(singleton-symbol (symbol apple))` | A datum structurally equal to `(quote (apple))`. |

For the second example the tail is the symbol `tail`. For the third, the head is itself a list and contributes one cell to the outer traversal. More generally, correctness of `spine` follows by induction along the finite tail. An atom returns zero. At a cons, the recursive call has the tail’s count and the enclosing `add` increments it with word arithmetic. The interpreter specification exercises these routines in a complete caller that subsequently returns its owner. [Interpreter §20](risp-interpreter-spec.md#s20)

The library evaluator proves these contracts for the three checked bodies. Both inspections preserve the input tree and allocation counter. The singleton result carries three consecutive fresh node identities. A Rust test checks that the signatures and bodies used in these proofs match the prepared library. [Library evaluator and contracts](../stdlib/Stdlib.lean) · [Source correspondence test](../compiler/tests/stdlib_ir.rs)

Lean proves that preparing the shipped source produces the typed module used by the machine contracts. For each valid portable argument, `shipped_library` gives a finite execution through host cleanup. The results are the outer tag for `is-cons`, the finite tail length modulo 2³² for `spine`, and a singleton tree containing the supplied spelling and three distinct node identities for `singleton-symbol`. The recursive `spine_exec` theorem also preserves the caller’s backing tree, suspended operands, continuation and token counter. The ownership checker also accepts the exact distributed source used for these contracts. Run `lake build LibraryPreparation` for the machine proofs and `cargo test -p risp-compiler --test stdlib_ir` for the Rust correspondence check. [Source image](../stdlib/StdlibMachine.lean) · [Machine and host contracts](../stdlib/SpineMachine.lean) · [Checked library preparation](../stdlib/LibraryPreparation.lean)
