# How risp checks a program

A function signature tells you which arguments a call accepts and what a normal return contains. Ownership determines which values are still available at the next expression. An effect row bounds the host operations and custom requests a call may make. An LF contract can say which arguments those operations must use.

## Start with one function

```lisp
(def twice ((A Copy)) ((x A)) (Pair A A)
  (pair x x))
```

Read the definition from left to right. The type parameter `A` must support copying. The one input `x` has type `A`. The result is a pair with both fields of type `A`. The checker verifies the body once using just that promise.

* `((inst twice U32) 21)` is legal. The result has type `(Pair U32 U32)`.
* Instantiating with `Datum` fails the `Copy` bound. Even an empty quoted list is owned.
* Removing the bound and writing `((A))` makes the body invalid. Its first use of `x` moves the value, so the second use has no value left. This holds even when every caller supplies a number.

The checker resolves names, checks arity and argument modes, substitutes explicit type arguments and checks the result against the declaration. An `if` needs a `Bool` and two arms of the same type. Both arms and unused definitions are checked. Only the selected arm executes. A call through `(invoke f x)` checks the parameter and result types in `f`'s `Fn` type and evaluates the callee before its arguments.

## What can be reused?

| Kind | Behavior |
| --- | --- |
| `Unit`, `Bool`, `U32`, `Symbol`, `Fn` | A value use copies. `U32` addition wraps modulo 2³². The script runtime also treats `I64`, `F64` and `Date` as copyable. |
| `Datum` | A value use moves. An unused value can be dropped. This discipline is called affine ownership. `match-datum` consumes a tree and `match-ref` inspects a shared tree. |
| `Pair` | Copyable if both fields are copyable. Moving one field leaves its sibling available. Using the whole pair requires both fields. |
| Script data | `String`, `Bytes`, `Json`, `List`, `Map` and `Result` move on value use. An immutable capture moves an affine value into a reusable closure when the closure is created. |
| `(Cont A R)` | A linear control obligation. Transfer a value of type `A` to the continuation in tail position, or forward ownership to another CPS function that returns `R`. |

A **place** names storage, such as `p` or `(field p 0)`. Initialization is tracked per field. After two branches join, a field is definitely available only if both predecessors leave it initialized. `assign-root` can restore a moved mutable owner. `replace-place` needs an initialized destination.

### A borrow lasts through its last use

```lisp
(def last-use () () U32
  (begin
    (let-mut x U32 1)
    (borrow r shared x)
    (let n U32 (load r))
    (assign-root x 2)
    (add n x)))
```

The load copies 1 into `n`. The shared loan ends there, so the assignment can change `x` to 2. Move the assignment above the load and it conflicts with a live loan. Try both files from the repository root.

```sh
risp run ownership/last-use.risp last-use
risp check ownership/write-before-read.risp
```

The first command prints `(word 3)`. The second reports a static error at the assignment. Shared loans may overlap each other. A unique loan excludes conflicting owner access and permits `write-ref`. Loading through either kind of handle requires a copyable value. A view can project a field while protecting its entire input place. A direct call keeps each shared argument protected as the remaining arguments are evaluated. Handles cannot escape through a returned value or a reusable closure.

[Core rules and loan analysis](risp-kernel-spec.md#s5) · [Executable type definitions](../kernel/src/lib.rs)

## What else can the checker establish?

### Effects and the contents of a file

```lisp
(def writer () ((path String)) (Fn (String) Unit)
  (begin (eprint "opening")
         (lambda ((text String)) Unit (write-file path text))))
```

```sh
risp effects examples/callback-rows.risp send-line
risp effects examples/factory-io.risp writer
risp effects examples/factory-io.risp writer --stage 1
RISP=risp risp lf/contracts/file-write.risp
```

The first row is `(read-line (row 0))`. Calling `send-line` adds the effects of the actual callback in parameter position 0. The next two rows are `(eprint)` for creating a writer and `(write-file)` for invoking it. The closure keeps the path supplied at creation.

An effect row is an upper bound. It leaves the request arguments, count, order and success open. Swapping `path` and `text` still type-checks and preserves that row. The last command checks stronger claims for [two custom writers](../lf/file-write.risp). For example, [the contract](../lf/contracts/file-write.risp) for `save-note` specifies the path as the directory, a slash and the name, and the payload as the prefix `"note: "` followed by the text. The rule checks a supported body shape for every input. A host may still deny the request or report a write failure. Use [restricted execution](restricted-scripts.md) to enforce file grants.

A [custom effect handler](risp-host-io.md#custom-effect-handlers) answers requests using a linear continuation. For example, `perform Log.log` contributes `Log` to the row. A clause that prints the message and resumes with Unit replaces this request with `print`. A clause that only resumes discharges it without I/O. Callback row variables can carry exclusions such as `(without (row 0) Log.log)`.

Operation payloads and replies can include closures. [The logger example](../examples/handler-callbacks.risp) has creation row `()` and invocation row `(print)`. A direct handler resumption can also be used as an expression. In [the counting example](../examples/resume.risp), `(resume k (unit))` replies with Unit and produces a U32. Code after the resumption runs in the enclosing scope and contributes to the handler's row. The checker verifies the remainder as an ordinary closure and the transfer as a one-shot tail call.

### Control, staging and scripts

* A `Cont` can be consumed by `(resume k value)` or forwarded by a tail call such as `(invoke f k)`. Each identity resumes at most once, and exactly once on normal completion. An error value returned normally still counts. An unhandled failure while computing `value` can prevent resumption. [Polymorphic example](../examples/polymorphic-cps.risp)
* `risp analyze` checks written templates before generation, including unselected branches. `risp residual` shows the resulting ordinary code. `risp check` prepares the program and checks embedded proofs. `risp prove` checks a separate LF contract against the program. [Staged example](../examples/generated-inc.risp)
* Use `risp edit` or `risp repl` to try expressions, `risp test` for concrete examples, `risp FILE` to run a script and `risp build FILE -o PROGRAM` to make an executable. Scripts can use collections, streams, files, processes and signal polling. [Script guide](scripting.md) · [Command reference](risp-command-line.md)

## What Lean proves

Run the proof and its executable comparisons from the checkout with Lean 4.32.1 and Lake.

```sh
lake build TypeSoundness SoundExample
lake env lean --run conformance/TypeSoundness.lean
```

The [main theorems](../kernel/lean/TypeSoundness.lean) live in `Risp.Core.Sound`. They cover the ordinary Lean core accepted by `Graph.prepare`, with `Unit`, `Bool`, `U32`, `Symbol`, `Datum`, pairs, function labels, closed lambdas, generics, recursion, local mutation, views and shared parameters.

**Value safety.** For every checked module, resolved signature, well-typed argument list and nesting depth, `call_soundness` excludes `fault`. The executable value evaluator either runs out of call depth or returns a value of the instantiated result type. `limit_soundness` proves that either every depth times out or one typed value is returned at all sufficiently large depths. This allows infinite recursion. The depth counts nested calls and differs from the CLI's transition budget.

**Resource safety.** For every definition in the same module, `type_soundness` also supplies a memory and loan execution along every finite path of its source control graph. Each prefix has its required initialized leaves and intact live loans. Both abstract steps are enabled. The proof allows either arm of a branch and handles caller-side argument evaluation and dispatch. The callee has its own checked graph.

**Public calls.** `source_soundness` starts with the original bytes accepted by `Graph.prepare` and a public request accepted by `Machine.initial`. It derives a well-formed concrete initial state, both module guarantees, and valid portable encoding of every successful result of `Sound.execute`. The caller supplies no successful execution or runtime invariant as a premise.

To check the assumptions locally, save the following in a Lean file and run `lake env lean FILE.lean`. The example obtains both guarantees from the checker's own result. Each printed dependency list contains only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import SoundExample
open Risp.Core
open Risp.Core.Sound

example (checked : Graph.CheckedModule) : SoundModule checked.source.image :=
  type_soundness checked

#print axioms type_soundness
#print axioms source_soundness
#print axioms limit_soundness
#print axioms scalar_agreement
#print axioms Risp.Examples.increment_agreement
```

### How the proof works

1. [Store typing](../kernel/lean/SoundStore.lean) relates each lexical slot to a value, snapshot or local reference. Reading a typed path succeeds. Updating it preserves the environment's types. A write through a unique reference changes the original target even under shadowing.
2. [Structural induction](../kernel/lean/SoundEval.lean) covers every constructor of the existing `Core.Rule` judgment. Each successful expression returns a typed value and a store that still fits its environment. This lets the next operand use the updated store.
3. [Call typing](../kernel/lean/SoundCalls.lean) handles generic substitution, argument binding and function pointers. Induction on call depth discharges the hypothesis about callees, including mutual recursion. [Depth stability](../kernel/lean/SoundDepth.lean) proves a larger budget preserves every completed result.
4. [Resource paths](../ownership/SoundPaths.lean) follow the source control choices from a blank graph state. The proof keeps the initialization and loan checks at the same position, establishes compatibility at overlapping targets and keeps a pending shared argument pinned until dispatch.

### When the models return the same value

For the [scalar fragment](../compiler/lean/SoundScalar.lean), `scalar_agreement` proves equality of results across the new value evaluator, the ordinary Lean machine and the compiler's target expression. A checked scalar body can use variables, literal values, wrapping addition, zero tests, symbol equality and nested conditionals. The proof starts with a prepared module, a reconstructed body and public scalar arguments. It derives a terminating concrete run with an empty final store. It also proves that one level of call depth suffices for the value evaluator.

[The increment proof](../examples/SoundExample.lean) instantiates this result with the bytes of [increment.risp](../examples/increment.risp) for every 32-bit input. Try the wraparound case.

```sh
risp run examples/increment.risp inc '(word 4294967295)'
```

The result is `(word 0)`. Lean checks the general theorem even if you never run this example.

### Scope of the guarantee

The value evaluator retains complete values after moves and uses read-only snapshots for shared inputs and borrowed datum children. The graph separately tracks which accesses are legal. The proof does **not** yet connect these two projections to every intermediate state of the concrete machine with holes, allocation identities and cleanup. The [executable comparisons](../conformance/TypeSoundness.lean) compare selected results with that machine. [Concrete certificates](../ownership/MachinePrefixes.lean) check individual runs.

The full script runtime and native compiler have broader syntax. Separate Lean developments cover [I/O and callback effects](verification.md#string-literals-and-host-io), [linear continuations](verification.md#linear-cps-control), [LF write contracts](../lf/LFFileWriteFactory.lean) and [compiler fragments](verification.md#compiler). These results have individual source and host assumptions. A general proof for every accepted Rust frontend program, native executable and OS interaction remains open.
