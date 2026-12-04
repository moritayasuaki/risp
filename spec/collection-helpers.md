# Transforming a list

Each helper infers its element and result types from the list, seed, and callback. Callbacks may be function values, captured lambdas, or expressions that create a function. An expression that supplies a list, seed, or callback runs exactly once, from left to right. Even an empty list evaluates all operands.

| Expression | Callback | Result |
| --- | --- | --- |
| `(list-map xs f)` | `T → U` | One output per input in its original position |
| `(list-filter xs keep)` | `T → Bool` | The subsequence whose predicate returned true |
| `(list-fold xs seed step)` | `(A, T) → A` | Left fold. The first operand of each call is the current accumulator. Empty input returns the seed. |
| `(list-sort xs)` | None | A stable ascending sort |
| `(list-sort-by xs key)` | `T → K` | A stable ascending sort by the computed key |

For example, the CSV converter can turn an entire row into JSON with one expression.

```lisp
(def as-array () ((row (List String))) Json
  (json-array (list-map row (lambda ((cell String)) Json (json-string cell)))))
```

Use a captured lambda to compute with a value supplied by the caller. Here each captured prefix is used on every element of that call.

```lisp
(def label () ((prefix String) (xs (List String))) (List String)
  (list-map xs (lambda ((s String)) String (string-concat prefix s))))
```

The helpers inspect a list operand, so a local list is available for subsequent operations. Filtering and keyed sorting pass owned values to their callbacks and retain the original elements. Folding transfers ownership of its seed and each intermediate accumulator. The input and result must fit in memory. Use the file streaming primitives for incremental processing. [CSV converter](../examples/csv-to-json.risp) · [Streaming](streaming.md)

## Sorting

The key can be a Boolean, `U32`, `I64`, `F64`, `Date`, string or symbol. Direct sorting accepts a list of those same types. Strings and symbol spellings use case-sensitive lexical order. Dates use calendar order and false sorts before true. Binary64 sorting orders negative zero before positive zero and puts NaNs after positive infinity. Equal keys retain the order of the input records.

`list-sort-by` calls the key function once per item, in input order. All key callbacks finish before sorting starts. This makes its I/O independent of the sorting algorithm. A failing callback stops traversal at that item, preserving completed host effects.

## Effects and verification

All four callback-taking helpers union the effects of evaluating the operands with the callback's invocation row. The row for `(list-map xs f)`, where `xs` and `f` are formals zero and one, is `((row 1))`. When `f` returns a closure, obtaining the list uses its first stage. Invoking a returned element uses its next stage. Filtering and sorting instead preserve the latent effects of the original elements. A fold accounts for both the initial accumulator and functions produced by later steps.

Lean proves that a continuation-based traversal and a compiled left fold yield the same observations for the same callback program, host replies and starting state. Its row theorem tracks the invariant of each accumulator, including a contract for every closure in the result of map. Its sorting theorem preserves the relative order of equal keys. These theorems use abstract typed plans and the existing higher-order I/O model. The source checker, native emitter, dynamic VM values and scalar comparison rules are exercised in the cross-engine tests. [Collection proofs](../compiler/lean/IOCollections.lean) · [Runtime and row checks](../compiler/tests/collections.rs)
