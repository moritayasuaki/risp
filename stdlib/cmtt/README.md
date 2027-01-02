# Executable contextual code in Risp

Import [cmtt.risp](../cmtt.risp) by file path. Paths in an import are relative to the importing file. The existing binary has a fixed table of embedded modules, so this source library uses `stdlib/cmtt.risp` from the checkout root. It only needs Risp, the bootstrap reader and the standard library.

## Try it

Run this from the checkout root to generate ordinary Risp that exports `answer`.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" - <<'RISP'
(import "stdlib/cmtt.risp" cmtt-read contextual-bounded)
(def main () () (Result Unit)
  (begin
    (let-ok tree (cmtt-read
      "(contextual (phases 1) (base) (emit answer () U32 (box () U32 (add 40 2))))"))
    (let-ok code (contextual-bounded tree 100))
    (ok (print code))))
RISP
```

For structured declarations, [the two-phase example](../../lf/library/examples/nested-context.risp) defines a quoted `Datum` producer and uses `read-contextual`. The producer is an ordinary trusted Risp function. For source including string and numeric literals, pass its text to `cmtt-read`. It reads exactly one module as arrays and token strings, preserving literal spelling. Hand-built trees pass the same token checks before rendering.

## CLI, compiler and editor

Run the [source CLI](../../interpreter/cli.risp) from the checkout root. The [workspace command](../../tasks.risp) `risp tasks cmtt` forwards arguments, streams and exit status to the same script without starting a build. Set `RISP` to select the interpreter for child processes. It defaults to `target/debug/risp`.

```sh
export RISP="${RISP:-target/debug/risp}"
"$RISP" tasks cmtt --help
"$RISP" tasks cmtt analyze examples/generated-inc.risp
"$RISP" tasks cmtt run examples/generated-inc.risp inc '(word 41)'
"$RISP" tasks cmtt compile examples/generated-inc.risp --emit lowered
"$RISP" interpreter/cli.risp --in-process prepare examples/generated-inc.risp
"$RISP" interpreter/cli.risp editor stages - < compiler/examples/advance.risp
```

The example returns `(word 42)` after replaying the inline proof. Use `-` as the source path to read a buffer from stdin. Place `--budget N` before the command to bound generator evaluation.

| Request | Preparation and result |
|---|---|
| `analyze FILE` | [Static analysis](analyze.risp) checks the written program and templates and lists public names. It skips generation and LF replay. |
| `check [--json] FILE`, `prepare FILE` | Check the whole program. `prepare` gives the entire JSON image. A rejected check returns status 1. |
| `describe`, `origins`, `stages`, `residual` | Select the public summary, origin table, phase history or runnable ordinary module. Generated helpers stay private behind an explicit export. Only `residual --raw` removes that filter for kernel replay. |
| `run`, `trace`, `effects`, `prove`, emission and certificate commands | [Runtime dispatch](../../interpreter/commands.risp) passes the prepared module to the existing interpreter. Use `run FILE -- ARGS...` for a script. The `prove` command expects a separate native LF contract. |
| `compile FILE ...` | The [Risp compiler](../../compiler/STAGING.md) consumes the normalized tree, phases and executable forms from one full preparation. Partial views such as `--phase 0` reject inline proofs. |
| `metadata FILE` | Compare written templates without generator evaluation or LF replay. |
| `repl FILE` | Start a full-host interactive session with the public interface of the prepared module. |
| `editor [--linked] MODE FILE [BYTE]` | [Editor review](../../interpreter/editor/review.risp) returns JSON for `check`, `stages`, `modules`, `definition` or `explain`. The cursor is a zero-based UTF-8 byte offset in the original buffer. |

The [input adapter](source.risp) preserves byte positions across shebangs and CRLF. Named ordinary imports use the native linker at the file's original location. Standard input resolves imports from the working directory. The compiler accepts runtime imports alongside a staged or contextual envelope. The [draft editor](../../draft/README.md) uses the CLI for static analysis, preparation and checking candidate completions.

Editor review uses the [restricted checker](#restricted-in-process-checking) by default. It accepts a buffer with embedded standard imports. It never invokes the user's entry point or retries with host access. Use `--in-process` for the same checks in `analyze`, `check`, `prepare`, `describe`, `origins`, `stages` and `residual`. The CLI still reads the requested input and writes its response. The `restricted FILE --` command checks the program in process before passing the residual to the native restricted runtime. Grants control runtime access only.

### Runtime imports

A staged module may import runtime definitions by name or alias. The same names are available in base definitions and all written runtime templates, including untaken branches. Generators cannot evaluate imported functions. A single envelope declares its public functions through base definitions and `emit`. A separate `export` beside the envelope is an error. Linked modules cannot contain inline LF.

The [example](../../interpreter/tests/cmtt/runtime.risp) calls `plus-two` under the alias `bump`. Only `answer` is callable after reloading the residual. The last command opens a full-host session. Enter `(answer)` to get `(word 42)`.

```sh
file=interpreter/tests/cmtt/runtime.risp
"$RISP" interpreter/cli.risp analyze "$file"
"$RISP" interpreter/cli.risp editor --linked definition "$file" 107
"$RISP" interpreter/cli.risp compile "$file" --emit residual | "$RISP" check -
"$RISP" interpreter/cli.risp repl "$file"
```

`editor --linked` explicitly selects the file-aware host checker. It can load dependencies and never runs top-level expressions. It cannot be combined with `--in-process`. The desktop editor keeps its existing permissions for background review and restricted sessions.

The checkout adapter works with an earlier binary for a contextual entry that imports ordinary modules. Importing a **generated library** as a dependency, entering envelopes directly at the native prompt and changing the direct CLI's residual format require an interpreter containing the updated host code.

### Direct CLI and desktop preparation

The CLI and desktop workers embed the same [Risp bridge](../../interpreter/cmtt/bridge.risp) and [stage inspector](../../interpreter/cmtt/trace.risp). Both accept `staged` and `contextual`. An ordinary module without generated dependencies skips the bridge. The [module loader](../../interpreter/src/modules.rs) links the bridge from a fixed set of embedded sources. A document cannot import those private sources or redirect preparation to a file on disk.

1. `cmtt-plan` normalizes the envelope, reserves names from inline LF and projects the byte locations of ordinary templates. The [host adapter](../../interpreter/src/stage.rs) checks every template in the ordinary kernel, including unreachable code. Analysis stops here. Compile-only metadata uses the written normalized envelope.
2. `cmtt-build` specializes the checked plan once with a shared 1,000,000-tick budget. The editor shows reachable packages from this evaluation. Its stage report and the residual use the same private names.
3. The [interpreter](../../interpreter/src/lib.rs) checks the residual definitions and checks the original LF blocks against the public interface. The desktop checker can inspect effects without running top-level expressions. Interactive calls cannot name private helpers.

The native linker checks every written template across the dependency graph before generating any module. It resolves imports, aliases and private names in the same scope during both checks. A REPL submission installs its declarations only after a successful check. Re-entering a public name keeps packages still used by other exports.

`risp residual FILE` and the residual in `risp describe FILE` include the public export list for linked and generated modules. Use `risp residual --raw FILE` only for tools that need the unfiltered kernel definitions. Reloading raw definitions exposes private helpers.

Both bridge entries have empty effect rows and run with no grants. They never dispatch the CLI or start another process. This path uses the regular kernel for ordinary code and LF. The restricted checker described below remains a separate option for Risp scripts.

An executable built before this change still contains its previous evaluator. To exercise the Risp side with that executable, use the checkout commands above or run the bridge tests directly.

```sh
"$RISP" test interpreter/editor/tests/bridge.risp interpreter/editor/tests/trace.risp
"$RISP" effects interpreter/cmtt/bridge.risp cmtt-plan
"$RISP" effects interpreter/cmtt/bridge.risp cmtt-build
```

## Choose a form

- Use `(contextual (phases N) (base ...) (emit name (inputs ...) result generator) ...)` for the full staged language. A `box` moves forward one phase, and a `clo` computes its producer in the preceding phase. Its named arguments are evaluated in declared order in the caller's phase. Runtime templates use ordinary Risp, including effects and handlers where supported by the host.
- The [kernel staging syntax](../../spec/risp-kernel-spec.md#s13) with `staged`, `code` and positional `splice` is also accepted. Both forms use the same Risp evaluator.
- Compact `(contextual (letbox ...) ... (emit name (box ...)))` supports typed visitors and context abstraction over the smaller `U32`, `Bool`, `Datum` language. A compact module can supply a box inside a phased generator. The [proof adapter](../../lf/library/contextual.risp) adds dependent checking and erasure for proof clients.

## API

| Procedure | Result |
|---|---|
| `cmtt-read source` / `read-contextual file producer` | One structured module from source or a trusted producer |
| `elaborate-contextual tree` | Normalized staging syntax for compiler clients, before validation |
| `stage-contextual tree` | Statically checked syntax, without generator evaluation |
| `contextual-bounded tree ticks` | Checked ordinary source with a shared evaluation budget |
| `contextual-residual tree` | The phased result with 1,000,000 ticks |
| `contextual-direct tree` | Direct function calls for compact boxes, phased evaluation for explicit phases |
| `cmtt-analyze-restricted source` | Check ordinary code and written templates, returning public names as `(Result (List Json))`. Skip generation and LF replay. |
| `cmtt-check-restricted source` | In-process JSON verdict for ordinary code and inline LF, with staging disabled |
| `cmtt-check-restricted-modules entry sources ticks` | Check a supplied graph of ordinary or staged modules. Return a JSON verdict with the failing file and source location on error. |
| `cmtt-prepare-restricted source` | In-process `(Result Json)` for a whole program, including CMTT staging |
| `cmtt-prepare-restricted-report source ticks` | In-process preparation with a build budget and structured diagnostics |
| `cmtt-verify-lf-restricted blocks` | In-process `(Result Unit)` for a list of structured LF blocks without executable definitions |
| `cmtt-prepare source` | Complete program checked with the default build budget, including inline LF replay |
| `cmtt-prepare-bounded source ticks` | The same preparation with an explicit build budget |
| `cmtt-prepare-report source ticks` | JSON success or structured diagnostic |
| `cmtt-stage-source source ticks` | Checked structured result with byte offsets in the original text |
| `cmtt-stage tree ticks` | The same structure for a token tree, with unavailable coordinates set to JSON `null` |
| `cmtt-stage-source-linked source imports ticks` / `cmtt-stage-linked tree imports ticks` | Structured staging with caller-supplied runtime imports |
| `cmtt-link tree imports` | Checked source with caller-supplied runtime import forms |
| `map-contextual tree visitor` / `map-contextual-direct tree visitor` | Compact boxes checked before and after traversal |

The [phase API](phases.risp) provides `inspect-phase`, `inspect-through`, `inspect-phases` and `residual-forms` on normalized trees. Phase indices start at zero. Inspection and linking use the same fresh names.

## Restricted in-process checking

The six restricted entry points use a [checker implemented in Risp](restricted.risp). Each has an empty host-effect row. They use no child processes, environment variables, filesystem access or native checker calls. The caller supplies all input. The regular `cmtt-prepare` entry points retain the full native checker.

Use `cmtt-check-restricted` to validate ordinary definitions and LF without running a generator. Use `cmtt-prepare-restricted` to handle `staged` or `contextual` envelopes too. The same in-process checker validates every written template before evaluation and the reachable definitions and wrappers after linking. Proofs may name public functions only. Replay follows internal calls in the checked residual. The report and any returned image carry `"checker":"risp-restricted"` to distinguish their trust boundary. An error never triggers a retry through the native checker.

| Check | Coverage |
|---|---|
| [Declarations](local-decls.risp) and [expressions](local-expr.risp) | Recursive functions, generics and `Copy` bounds, mutable and shared arguments, projection views, closures, effect operations, handlers and continuations. Includes Datum and Result matching, `let-ok`, loops, pairs, collections and [primitive signatures](local-ops.risp). Checking a host call only examines its arguments and types. |
| [Ownership](local-flow.risp) and [control flow](local-control.risp) | Field moves, reinitialization, branch joins, loops, loan liveness, callback captures and continuation transfer. |
| [LF](local-lf.risp) | [Name resolution](local-lf-resolve.risp), ordered families, rules and theorems, dependent functions and [capture-avoiding normalization](local-lf-normal.risp). A rule may conclude only in a user family and remains an assumption. |
| [Word evidence](local-word.risp) | `core` for public monomorphic functions with one to four owned word arguments and a word result, unary `by-run` and `by-affine`, and [guarded single and mutual induction](local-word-induction.risp). |
| [File evidence](local-lf-write.risp) | Writer functions and factories, indexed paths and text. Proofs inspect the checked syntax. They never read or write the referenced files. |

[Embedded interfaces](local-imports.risp) supply the exports of `std/cli`, `std/core`, `std/csv`, `std/date`, `std/http`, `std/json`, `std/os`, `std/sqlite` and `std/test`. Whole-module imports, selected names and aliases are available to ordinary bodies and written templates. Single-buffer review cannot open file or package imports. Supply their sources in memory as shown below, or use the file-aware checker. In-process residuals retain standard imports. Raw kernel output requires a module without imports. As in the regular linker, a source with `import` or `export` cannot also include inline LF. For proof-only input, pass a `(List Json)` of complete `(lf ...)` trees to `cmtt-verify-lf-restricted`. This checks the tokens directly without executable bindings.

### Check a module graph in memory

Pass a `(Map String)` of source texts keyed by canonical, slash-separated names. The [module checker](local-modules.risp) resolves relative imports against each importing source, including `.` and `..` components. Absolute names and paths that escape the supplied root are rejected. A `pkg/` import names an already resolved source in the map. The checker does not download packages or resolve versions. Entries cannot override `std/` modules.

```lisp
(import "stdlib/cmtt.risp" cmtt-check-restricted-modules)

(def review () () Json
  (begin
    (let library "(contextual (emit answer (box () U32 42)))")
    (let entry "(import \"lib.risp\" (answer as value)) (def f () () U32 (value))")
    (let files (map-put (map-empty String) "lib.risp" library))
    (cmtt-check-restricted-modules "main.risp" (map-put files "main.risp" entry) 100)))
```

Only reachable modules are visited. Each is prepared once with the supplied per-module build budget. Private bodies are checked before the public interface is available to importers. Cycle, missing source and type errors identify the source that failed. A successful verdict does not expose an executable image that could resolve imports against different files later. See the [module tests](../tests/cmtt-restricted-modules.risp) for ordinary, contextual and package dependencies.

### Replay and comparison with the native checker

[Replay planning](local-word-plan.risp) assigns a distinct location to each binding and records implicit Result conversions and sort key types. The [evaluator](local-word-run.risp) threads updates through operands, nested scopes, branches and loops in execution order. The [state tests](../tests/cmtt-replay-state.risp) include shadowing an owner while writing through an existing loan. The [primitive tests](../tests/cmtt-replay-ops.risp) cover numbers, text, bytes, maps, JSON and stable sorting.

The checker distinguishes [host effects](local-word-host.risp) from [unhandled operations](local-word-effects.risp). Replay supports continuation calls, grouped handlers, forwarding and [non-tail resumption](local-word-resume.risp). A clause runs outside the matching group. Deferred callbacks run on the completed answer in reverse order. The [handler tests](../tests/cmtt-replay-handlers.risp) check derivation heights as well as results.

The [differential tests](../tests/cmtt-parity.risp) use the existing Risp binary only as a reference. No checker API starts a child process. Test agreement does not establish equivalence on every input. In particular, multiple errors may be reported in a different order, and higher-order effect analysis can be conservative when callback bindings are mutated.

Preparation uses the same [build limits](#safety-and-limits) as the other CMTT APIs. Restricted LF checking and conversion share 1,000,000 visits with a depth limit of 256 and a 16,384-byte limit on individual encoded normal forms. Word replay and affine checks allow 10,000 visits and 256 levels per proof. Replay also bounds aggregate values at 16,384 bytes. Exceeding a written `by-run` height gives `StaticError`. Exhausting a local safeguard gives `Limit` in the proof phase, including for some proofs the native checker accepts.

### Run without grants

The current `risp restricted` loader accepts only embedded standard imports. First use `residual` to link the [test script](../tests/cmtt-restricted.risp) and its checkout-relative imports into one ordinary source file. This step requires no compilation. Then run the resulting script under the restricted host with no grants.

```sh
export RISP="${RISP:-target/debug/risp}"
script="$(mktemp)"
"$RISP" residual stdlib/tests/cmtt-restricted.risp > "$script" &&
  "$RISP" effects "$script" main &&
  "$RISP" restricted "$script" --json --
```

The expected effect row is `()`. A successful restricted invocation exits with status zero and prints nothing. The script checks ordinary and staged examples, supplied imports, loan updates, sorting, handlers and both successful and rejected proofs.

## Whole-program preparation

Use [`cmtt-prepare`](prepare.risp) for a complete source file. For example, [generated-inc.risp](../../examples/generated-inc.risp) stages a function and proves its result at 41. This command prints the public signature only after checking the proof.

```sh
"$RISP" - <<'RISP'
(import "stdlib/cmtt.risp" cmtt-prepare)
(def main () () (Result Unit)
  (begin
    (let-ok source (try-read-file "examples/generated-inc.risp"))
    (let-ok image (cmtt-prepare source))
    (let-ok public (from-checked (json-get image "signatures") "missing interface"))
    (ok (print (json-stringify public)))))
RISP
```

`cmtt-prepare` and `cmtt-prepare-bounded` return a [structured image](#structured-results) with the following additional fields.

| Field | Contents |
|---|---|
| `signatures` | Public function names mapped to `typeParameters`, `parameters` and `result` from the checked definitions |
| `proofs` | Top-level `(lf ...)` trees in source order, excluded from executable `forms` |
| `proofSpans` | Original span trees parallel to `proofs` |
| `imports`, `importSpans` | Written imports and matching byte spans, retained for navigation |
| `exports` | Ordinary module interface including importable views and effects. `public` lists callable functions only. |

A file can contain ordinary declarations, a single `staged` or `contextual` envelope, or just LF. LF blocks can precede, follow or separate ordinary declarations. Only runtime imports may accompany an envelope as other executable items. In the file adapter, `forms` contains the standalone linked runtime program for a generated entry. Its `residual` and `origins` describe the entry module before dependency names are rewritten. In ordinary programs `input` and `spans` are arrays of executable forms and their locations, and the phase arrays are empty. Ordinary imports resolve as for `risp check --json -`, relative to the current directory. The existing linker rejects inline LF in files using `import` or `export`.

For staged files CMTT checks all written bodies, runs the generators once, checks the linked module and replays the LF blocks together. The native LF checker sees the ordinary residual definitions, including public wrappers. This preserves `by-run` derivation heights. The replay input omits the generated `export`. Private names are chosen against *every* executable and LF token, so no proof can refer to a private helper. The runnable `forms` retain the export boundary. Inline LF permits declared rules as assumptions. Use the [proof library](../../lf/library/README.md#the-native-proof-foundation) for stricter rule policies.

### Diagnostics

`cmtt-prepare-report` returns JSON directly. Success has `version: 1`, `ok: true` and `program` containing the image. Failure has `ok: false` and no partial program. The fields `code`, `class`, `message`, `file`, `offset`, `line` and `column` follow the interpreter's JSON format. The additional `phase` identifies `read`, `check`, `build`, `proof` or `host`. Offsets count bytes from zero. Lines and Unicode columns start at one. A build limit can include an exclusive `end` offset.

The checker keeps type errors pending while resolving names, then checks unreachable runtime templates before generation. LF replay preserves byte offsets by replacing the single executable envelope with whitespace and appending the checked definitions. For synthesized nodes the location can be the enclosing source expression, including an `emit` or `splice` where older interpreters reported byte zero. Exact wording and the first error in a file with several faults can differ. The [whole-program tests](../tests/cmtt-program.risp) include comparisons with the existing interpreter.

## Structured results

Use `cmtt-stage-source` when presenting generated code alongside its source. The reader takes one executable module. This example prints the source locations and call targets of a lift, its enclosing template and the exported wrapper.

```sh
"$RISP" - <<'RISP'
(import "stdlib/cmtt.risp" cmtt-stage-source)
(def main () () (Result Unit)
  (begin
    (let src "(contextual (phases 1) (base) (emit answer () U32 (box () U32 (clo () U32 (lift U32 42) ()))))")
    (let-ok image (cmtt-stage-source src 100))
    (let-ok origins (from-checked (json-get image "origins") "missing origins"))
    (ok (print (json-stringify origins)))))
RISP
```

All four structured entry points return `(Result Json)`. The [evaluator](phase-eval.risp) runs once, with a single budget across all phases. A failed check or exhausted budget returns an error without a partial result.

| Field | Contents |
|---|---|
| `input` | The input token tree before elaborating contextual syntax |
| `staged` | The normalized generator used for this run, present only for staged or contextual input |
| `spans` | A tree parallel to `input`. Each node is `[start, end, children]`, with an empty children array for an atom |
| `residual` | Base declarations, one definition per reachable private package, then wrappers, in link order |
| `public` | The names of base functions and explicit exports in declaration order |
| `origins` | One record per residual declaration in the same order |
| `phases` | Zero-based `(phase index (packages ...) (roots (name helper) ...))` trees. Each snapshot includes all packages allocated in that phase, even those later discarded |
| `phaseOrigins` | One array per phase, aligned with the package definitions in that snapshot |
| `forms` | Runnable ordinary module forms, including any runtime imports and the closing `export` |

Render `forms` to keep helpers private. Use `residual` and `public` together for consumers that manage visibility themselves.

Each [origin](origins.risp) contains `name`, `kind` (`base`, `template`, `lift` or `export`), `start`, `end` and `calls`. All ranges are zero-based UTF-8 byte intervals with an exclusive end. Index the original bytes, including comments and whitespace. Tree-only inputs have `null` for `spans` and each byte offset. They still carry kinds and targets.

Each generated call has `target`, `start` and `end`. A wrapper points to its generator expression. A slot call points to the original `splice` or `clo`. The array follows residual expression order, including repeated calls to the same helper. Direct source calls and quoted data contribute no edges. A compact `ctx-app` supplies the location for its synthesized template and schema call, with each argument binding supplying its own call location. The [differential tests](../tests/cmtt-origins.risp) compare these records for kernel syntax with native origins after aligning fresh helper names.

## Safety and limits

All written templates, including unused branches, undergo ordinary Risp type and ownership checking before evaluation. [Private names](names.risp) are chosen against source identifiers and explicit imports. Names beginning with `__cm-` are legal. Quoted data, symbols, string literals and public names keep their original values.

The [build limits](../tests/cmtt-limits.risp) are 1 to 128 phases, 96 simultaneously active package calls and at most 1,000,000 evaluation or quotation visits. A smaller explicit budget applies across all exports, arguments, folds and phases. Entering a phase root charges its body without an extra call-expression tick. The reader allows 256 nested lists. Parsing, checking, linking, trusted producers, visitors and runtime execution are outside the build budget. The native and restricted LF checkers have separate proof limits. Exhaustion is inconclusive.

The default [host adapter](direct.risp) requires child-process access to `risp check --json` for ordinary code and LF checking. The library performs staging itself.

```sh
"$RISP" test stdlib/tests/cmtt*.risp bootstrap/tests/reader.risp
"$RISP" test interpreter/tests/cmtt_cli.risp interpreter/editor/tests compiler/tests/staging
"$RISP" test lf/library/tests/phase_parity.risp
```
