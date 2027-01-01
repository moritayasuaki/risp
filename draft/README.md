# Risp draft interchange, version 1

This experimental editor format saves the source tree of an unfinished program, including its type and expression holes. Opening the same snapshot in another editor preserves the user's decisions and recomputes what names each hole can see. The wire format is JSON. It adds no tokens to Risp program text.

The Python editor checks type equations and resolves bindings across ordinary functions, views, written templates and LF declarations. Inspection visits every written branch. For closed trees the editor sends expanded UTF-8 source over standard input to the [Risp CLI](../interpreter/cli.risp). [CMTT](../stdlib/cmtt/README.md) prepares staged programs and uses the existing interpreter to check ordinary code and replay LF proofs.

Closed contextual drafts and staged drafts with imports use the Risp analyzer for static inspection. Open phased drafts accept `box` with explicit phase counts from 1 to 128. Imported signatures and compact contextual forms require a closed draft. Draft imports are resolved from the repository root because the editor sends source over stdin.

## Snapshot format

Each UTF-8 snapshot has exactly the following five fields. Objects at any depth have distinct keys.

| Field | Meaning |
|---|---|
| `schema` | The literal string `risp-draft/1`. |
| `document` | A canonical lowercase, hyphenated UUID shared by revisions of one document. Use a fresh UUID when creating an independent document. |
| `revision` | A nonnegative integer that increases by one per edit. |
| `next_hole` | The first unallocated hole ID. Removing a hole preserves this high-water mark. |
| `forms` | An ordered array of top-level source trees. Each atom is its ASCII token spelling as a JSON string. Each proper list is an array. A hole is an object with exactly the fields `hole` and `id`. |

The only hole sorts are the strings `type` and `expr`. An ID is unique within its snapshot and strictly smaller than `next_hole`. All counters fit in the range 0 through 2⁵³−1. JSON numbers are reserved for metadata. Even a Risp numeral is a string in the source tree. JSON objects never denote quoted Risp data. In a datum, accept only arrays and §2 atom spellings and perform no resolution. A datum such as `["code","unbound"]` contains two ordinary symbols. A hole object inside that datum is invalid.

A new document conventionally starts at revision zero. Descendants keep the UUID. Moving an occurrence retains its ID and sort even when its tree path changes. An editor allocates new occurrences from its high-water mark, advances that mark past the largest allocated ID, and never reuses retired IDs. Copying a hole as a second independently editable occurrence requires a fresh ID. The reference `edit(parent, forms)` checks these rules for a parent and child. The format supports independent branches. There is no automatic merge operation or assumption that equal revision numbers identify equal snapshots. A single snapshot cannot establish historical non-reuse on its own.

## Opening a draft

1. Check the schema, identifier alphabet, counters, uniqueness and tree shape. Reject extra fields. A saved assertion about a type, scope, loan, generated function or origin has no authority.
2. Resolve bindings at their tree paths. Each interaction point has a sort, its source origin, a phase, visible declarations, type parameters and a type equation. Pair, function and staged code types preserve their component constraints. LF goals carry their expected kind or type and their local proof context.
3. A template starts a fresh future scope. A splice checks its producer in the preceding phase and its arguments in the current phase. Inspection also visits the step of a zero-iteration fold. LF replay remains pending until preparation.
4. Each expanded occurrence records its source path and expansion rules. The ownership analysis records known moves, protecting loans needed by the continuation and later uses of visible owners. A hole can contribute further moves and loan uses. Recheck the enclosing tree after each edit.
5. Inspection yields `Incomplete` for open drafts or `NeedsKernelPreparation` for a closed draft. The `prepare` command runs `describe -` on the expanded closed tree and returns its public function names, residual core and source provenance. It maps byte spans in definitions and generated calls back to draft paths.

The optional expansion sites are supplied separately from the saved snapshot. The map uses paths under `/forms` and one of the two Editor §22 rule names. For example, `--rules '{"/forms/0/5":"repeat-pair"}'` expands just the selected expression. The `expand` command reports each one-step result, the complete expansion, the source of each expanded occurrence and resolved executable references. Opening a direct Risp tree uses identity expansion. Quoted payloads are opaque.

## Edits and evidence

`give` takes one hole-free source fragment. `refine` takes a fragment containing at least one fresh hole whose ID meets the current high-water mark. Both operate at the source occurrence and recompute the expanded program. When the last hole closes, the editor runs `analyze -`. A proof whose conclusion depends on a replay receives its final verdict during `prepare`.

The Python entry point `classify(doc, selected, domains, budget)` enumerates the Cartesian product of finite candidate lists for **all** goals. It runs `check -` on complete expansions and compares selected answers by exact source-tree equality. Two distinct checked witnesses establish `Multiple`. Exhaustion of the full domain distinguishes `Unique` from `Impossible`. An unfinished search or an inconclusive check yields `Unknown` when it has fewer than two distinct witnesses. Each result carries its revision fingerprint, domain and equality.

## Suggestions and revision checks

A suggestion carries exactly `schema` (the string `risp-suggestion/1`), `document`, `base`, `id` and `fragment`. Here `id` names the selected hole and `fragment` is a hole-free source fragment. The snapshot fingerprint `base` is lowercase hexadecimal SHA-256 of canonical JSON for all five snapshot fields. Sort object keys by ASCII spelling, use no insignificant whitespace or final newline, preserve array order, and write all strings with ordinary JSON double quotes. All legal strings in these records’ snapshot inputs use ASCII characters that need no escaping. Integers have minimal decimal spelling. This is a revision check, not an authenticity claim.

A fill is eligible only when its document and fingerprint match the open snapshot. On adoption, insert it at the occurrence’s **current** path and recheck the complete draft. Neither an ID alone nor a saved suggestion proves that its contents still resolve. After an intervening edit, the author may make a new suggestion and validate it against that revision. Two descendants at the same generation can have different fingerprints.

## Run the example

Run these commands from `draft/`. The editor starts `target/debug/risp` from the repository root by default. Set `RISP` to the absolute path of another existing Risp binary to use it throughout preparation. There is no automatic build. For standalone Python operation, use a `PATH` without `lake` (see [Verified operations](#verified-operations)).

Use fresh output filenames in a directory that supports hard links. The command-line writer atomically publishes an entire new file and rejects an existing destination. A storage failure leaves the previous snapshot available.

```sh
python3 draft.py inspect staged-goals.json
python3 draft.py save staged-goals.json reopened.json
python3 draft.py propose reopened.json 2 '"k"' k.suggestion.json
python3 draft.py apply reopened.json k.suggestion.json after-fill.json
python3 draft.py inspect after-fill.json
python3 draft.py prepare after-fill.json
python3 -B test_draft.py
python3 -B test_editor.py
```

The example has three holes. Hole 0 is the result type annotation of a future function and its type is forced to `U32` in this fragment. Hole 1 is at phase 1 and can mention `x`. Hole 2 sits in the operand of `lift`, reached through a splice producer. It is at phase 0 and can mention `k`. Quoted occurrences of those spellings in the base definition create no goals.

The tests round-trip the file, resolve the three goals, and then rename the build binder from `k` to `offset`. The original suggestion becomes stale. A fresh suggestion containing `k` now fails scope checking, while `offset` succeeds. Other cases cover a moved hole, allocating a new occurrence, rejected reuse of a retired ID, a stale suggestion from a sibling revision, a wrong-phase splice argument and tampered metadata.


The `Editor` Lake target proves the refinement composition law for finite draft trees, including both published external expansions and opaque quotation. It proves that every accepted completion after an edit induces the same closed kernel tree and preparation result for the original draft. The proof quantifies over the preparation function. Correspondence between these abstract trees and the JSON implementation is exercised by tests.


## Verified operations

With Lake installed, free-form edits, `give` and `refine` call the compiled Lean editor to update the source tree and revision. The Python frontend checks scope and types around the edit and tracks expansion origins. Lean proves freshness and retirement of hole IDs, preservation of other active holes and equivalence of every completion after substitution. The serializer checks each unquoted atom against the ordinary reader’s symbol, Boolean and 32-bit numeral rules. Preparing a closed draft checks the source-map text against the Lean serializer before passing it to the Risp CLI. Finite-domain classification feeds the kernel outcome of each candidate substitution to Lean. Lean recomputes the selected fragment from its position in the Cartesian product, checks the supplied witness keys, and proves coverage and the verdict from that prefix. An inconclusive or unfinished search cannot produce a uniqueness claim. The standalone Python path remains available on installations without Lake. [Edit transition](EditorChange.lean) · [JSON endpoint](EditorWire.lean) · [Search verdicts](EditorSearch.lean) · [Worked example](../examples/README.md)
