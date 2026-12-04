# Bundled packages

The offline catalog includes two immutable releases. The index pins the SHA-256 of each package archive. [Index](index.risp)

| Package | Purpose |
|---|---|
| `text-lines@1.0.0` | Join a list of text lines with LF separators. |
| `retry@1.0.0` | Run a callback until it succeeds or exhausts a bounded number of attempts. [Source](sources/retry/src/lib.risp) · [Working command](../examples/retry-command/README.md) |

Run `risp pkg search retry` to discover the release. In a project, run `risp pkg add retry@1.0.0` and import `retry` from `"pkg/retry"`. The public function takes an attempt budget in `U32`, a delay in milliseconds in `U32`, and a callback of type `(Fn () (Result T))`.

```lisp
(import "pkg/retry" retry)

(def read-settings () ((path String)) (Result String)
  ((inst retry String) 3 100
    (lambda () (Result String) (from-tagged (try-read-file path)))))
```

A zero budget returns an error before running the callback. Otherwise the first call runs immediately. The first success returns its value. Each failure that has another attempt available triggers the supplied delay if it is positive. The final failure returns the final callback diagnostic. A sleep failure propagates directly. The effect row is `(sleep-ms (row 2))`, where `(row 2)` is the callback's invocation row. Effects that an earlier failed attempt performed are visible to later attempts. Use this helper for operations you intend to repeat.

The authored retry package and its manifest live in `sources/retry`. From there, `risp pkg pack /tmp/retry.rpk` reproduces the distributed archive. [Package tooling](../spec/tooling.md)
