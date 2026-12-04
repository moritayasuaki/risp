# Risp typed lookup

An experimental profile of Risp Draft 0.9 adds compilation units and named variants. Its first program accepts a key and a table from a host and returns either `(found n)` or `(missing)`. If the first matching row holds zero, the result is `(found 0)`. Both compilation units define a private function named `walk`. In `catalog` it searches the table. In `app` it unwraps a result using a fallback. The linker must preserve both meanings.

This profile is a separate extension proposal. The executable supports the fragment specified below. The Draft 0.9 kernel, the LF proof-replay convention, and the existing five specifications retain their published status. The sources and tests reside together in the project archive.

## The two source files

`examples/catalog.risp` exports the type `Lookup` and the function `search`. Its `entry` and `walk` functions are private. `examples/app.risp` imports the two exports and offers `lookup` and `or-default` to the host. Its result eliminator is ordinary Risp source.

```lisp
(def walk () ((result Lookup) (fallback U32)) U32
  (case Lookup result
    (missing () fallback)
    (found (n) n)))
```

Removing the `missing` arm makes this definition ill-typed, even though it is private. Giving the two modules’ variants identical constructor names would still produce two distinct types if each declared its own variant. Importing a type preserves its original identity.

## Source and linking rules

The reader uses the Draft 0.9 ASCII token grammar, including semicolon comments. `?` and `!` outside comments produce `ReadError`. Each file supplies exactly one explicit unit. The following grammar uses stars and brackets as specification notation.

```text
file        ::= (module M item*)
item        ::= (import M name+) | (export name*) | variant | def
variant     ::= (variant T ctor+)
ctor        ::= (tag) | (tag scalar)
scalar      ::= U32 | Bool | Symbol
type        ::= scalar | Datum | visible-variant-name
def         ::= (def f () ((x type)*) type e)
e           ::= numeral | #t | #f | x | (symbol identifier) | (symbol-equal e e)
              | (if e e e) | (f e*) | (make T tag [e])
              | (case T e arm+) | (match-datum e datum-arms)
arm         ::= (tag () e) | (tag (x) e)
datum-arms  ::= (nil e) (bool (x) e) (num (x) e) (sym (x) e) (cons (x y) e)
```

A unit contains exactly one export list, which may be empty. Only local definitions and local variant types may be exported. An import selects explicit names from another unit’s exports. Imports are unqualified in source. No two visible declarations may occupy the same name in the unit’s declaration namespace. Unit names must also be unique. Reject missing modules, cycles, unknown exports, and import collisions with `FrontError`. File order does not change the verdict or observable results. Signatures are collected before bodies, so local functions may be mutually recursive. New profile keywords have their written meanings only in this profile. The unit operators perform linking. The `make` and `case` forms are explicit typed operations.

Each declared type or function has an identity consisting conceptually of its defining unit and declared name. Implementations may assign internal integer IDs. Resolve every function reference at its definition site. Only exported functions enter the host call map, under a pair of names. Exporting a variant makes its constructors available with that type. Constructor names are scoped by their type. An exported function may carry a private variant through a call. Clients need the type to be visible to construct or match it by name.

## Types, ownership and evaluation

A variant has at least one distinct constructor. In this first profile a constructor has either zero fields or one field of type `U32`, `Bool` or `Symbol`. All such fields are copyable, hence each profile variant is copyable. This restriction avoids introducing ownership or destruction rules for affine variant fields. A `Datum` parameter remains affine. This executable fragment uses owned parameters, structural matching, scalar operations and direct calls. Shared loans, staging and LF belong to the larger language.

- To check `(make T tag e)`, resolve `T`, look up `tag` in that declaration, and check the payload against its declared scalar type. A nullary constructor takes no operand. The result has the nominal type `T`.
- To check `(case T e arms…)`, require the scrutinee to have type `T`. Require exactly one arm per constructor in declaration order and the prescribed number of fresh arm binders. All arm bodies must have the same result type. Missing or repeated arms fail static checking. Evaluate the scrutinee once and evaluate only the selected arm with its payload bound.
- Check all definitions and all written arms. Check call operands in left-to-right order. Reading an owned `Datum` in value position consumes its local slot. Each arm begins with the post-scrutinee initialization facts. After a branch, an outer affine variable is available only if every branch leaves it available. Pattern binders leave scope at the end of their arm.
- `match-datum` has the five Draft 0.9 cases in their existing order. In a cons arm the matched datum transfers ownership of each child to its binder. Locals and pattern binders have lexical identity, including under shadowing.

## Host calls and observations

The host builds an ordered list of rows. Each valid row is a datum cons with a symbol key in its head and an unsigned word in its tail, e.g. `cons(sym(pear),num(0))`. A table is a chain of cons cells whose heads are rows. Scanning stops at the first valid matching row. A malformed row is skipped, including one with the desired key but an invalid payload. An improper outer tail terminates the scan. Keys compare by exact spelling. The runner’s `NAME=WORD` notation describes input to the host; it adds no Risp source syntax.

| Request | Expected result |
|---|---|
| Look up `pear` in `apple=12 pear=0 pear=17` | `(found 0)` |
| Look up `pear` in `apple=12` | `(missing)` |
| Use fallback `9` on those two tables | `0` and `9`, respectively |
| Try to import `catalog.walk` | `FrontError` |
| Try to invoke either private `walk` from the host | `InterfaceError` |
| Remove a `Lookup` arm from a private function | `StaticError` |

The result spelling is decoded using the declared type of the selected export. The Risp program performs no I/O. The host reads files, constructs inputs and prints the result. The Rust emitter produces a standalone Safe Rust executable for one validated call, using fresh Rust names for the linked function and type IDs. The test-only Python and C11 backends consume the independently checked Python representation.

## How the component specifications fit together

| Component | Contract exercised by this profile |
|---|---|
| Standard library | `catalog` is an ordinary reusable Risp unit. Its public interface consists of one type and one function. The three Draft 0.9 standard procedures keep their existing definitions. |
| Editor | Within a typed draft, resolving `walk` requires the containing unit. A hole inside the `found` arm sees its payload binder at type `U32`. A future editor can display the origin `catalog.Lookup`. The runnable profile accepts complete sources. |
| Interpreter | Link the supplied units, check every body, and resolve host calls through the public map. Invalid calls and malformed or ill-typed programs fail before execution. |
| Compiler | Consume the checked identities and emit private, fresh Rust function names and one Rust enum per nominal variant. A typed host wrapper calls the selected export. |

## Proof and verification status

The Lean file models a well-formed table as a list of string–word pairs. It states that a found value comes from the first matching key, a result is missing exactly when the key is absent, the first duplicate wins even when its value is zero, and found-zero differs from missing. The Lean development also decodes arbitrary finite datum trees, retains valid rows in order and terminates at an improper tail. It proves the host encoder round trip and equality of each public function with the list specification after decoding. The release gate translates all six checked example bodies to Lean using resolved function and local identities and compares them to the definitions under proof. The translation and the Rust compiler and evaluator remain outside the mechanized proof.

The companion SMT model defines lookup recursively on a finite list datatype, over an arbitrary key sort with equality and 32-bit word payloads. Z3 discharged the empty-table and inductive cases of the first-match and missing-key equivalences. Two further queries established that an earlier zero wins over every later duplicate and that found-zero and missing have different constructors. All six counterexample queries returned `unsat`. The tests then changed the lookup definition to discard zero, to prefer a later duplicate, and to stop at the first different key. The solver found a counterexample for each mutation. Run `python3 tools/check_lookup_induction.py` to reproduce both results. This evidence applies to the SMT model of well-formed rows. Its correspondence with the Lean definitions has been reviewed by hand.

The portable reference interpreter, compiled Python and native C11 observations were executed for this release. The strict gate has also executed the Rust interpreter, compiled and run the emitted Rust, and elaborated the Lean scripts. See `README.md` and `verify.py` for the commands and release gate.
