# Signed numbers, floats and dates

Run `risp examples/shift-date.risp 2024-03-01 -1` to print `2024-02-29`.
The script reads both command-line arguments as strings and checks its conversions. Numeric and date operations are pure. Their inputs and outputs can appear in collections, generic functions, closures and residual executable code. All three scalar types satisfy `Copy`.

## Numeric literals and operations

| Type | Source examples | Range or representation |
| --- | --- | --- |
| `U32` | `0`, `42` | Unsigned words from 0 through 4294967295 |
| `I64` | `-42`, `+42`, `42i64`, `0i64` | Signed integers from −2⁶³ through 2⁶³−1 |
| `F64` | `-0.5`, `1e3`, `1.25E-3`, `42f64` | IEEE 754 binary64 |

Use ASCII digits. A sign on a whole-number literal selects `I64`. A decimal point, exponent or `f64` suffix selects `F64`. Source literals must round to finite values. Numeric arguments in the same arithmetic operation must have the indicated type. For example, `(f64-div (i64-to-f64 -5) 2.0)` evaluates to −2.5.

| Operation | Result |
| --- | --- |
| `i64-add`, `i64-sub`, `i64-mul`, `i64-neg` | `I64`, wrapping modulo 2⁶⁴ |
| `i64-checked-add`, `i64-checked-sub`, `i64-checked-mul` | `(Pair Bool I64)`, false on overflow |
| `i64-div`, `i64-rem` | `(Pair Bool I64)`, integer division toward zero and corresponding remainder. A zero divisor and −2⁶³ divided by −1 fail for both operations |
| `f64-add`, `f64-sub`, `f64-mul`, `f64-div`, `f64-neg` | `F64`, including signed zero, infinities and NaN |
| `f64-is-finite`, `f64-is-nan` | `Bool` |
| `i64-equal`, `i64-lt`, `i64-le`, `i64-gt`, `i64-ge` | `Bool`. The same suffixes work with `f64-` and `date-`. Floating comparisons with NaN yield false |
| `parse-i64`, `parse-f64` | `String` to `(Pair Bool I64)` or `(Pair Bool F64)`. Text uses ordinary numbers without a source suffix or surrounding whitespace. `parse-f64` accepts `NaN` and `inf`, including infinity from decimal overflow |
| `format-i64`, `format-f64` | `String` containing decimal text. Special float values format as `inf`, `-inf` or `NaN` |
| `i64-to-f64`, `u32-to-i64` | `F64` (rounded to nearest representable value) or `I64` (exact) |
| `f64-to-i64`, `i64-to-u32` | Checked `(Pair Bool I64)` or `(Pair Bool U32)`. Float conversion accepts finite values in [−2⁶³, 2⁶³) and truncates toward zero |

Checked number operations return zero alongside a false success flag. Inspect the flag before using the value. Use `(field result 0)` for success and `(field result 1)` for the value.

## Calendar dates

`Date` represents a day in the proleptic Gregorian calendar, from `0001-01-01` to `9999-12-31` inclusive. Computations depend only on their arguments.

| Operation | Result |
| --- | --- |
| `(date-parse text)` | `(Pair Bool Date)` for an exact four-digit year, two-digit month and two-digit day separated by hyphens. Checks leap years and month lengths |
| `(date-format d)` | ISO date as a `String` in `YYYY-MM-DD` form |
| `(date-add-days d n)` | `(Pair Bool Date)` for a signed `I64` day offset. An out-of-range result fails |
| `(date-days-between start end)` | `I64` equal to end minus start, measured in days |
| `date-year`, `date-month`, `date-day` | `I64` calendar components |
| `(date-weekday d)` | `I64` with Monday = 1 through Sunday = 7 |

Checked date operations return `0001-01-01` alongside a false flag on failure. The ordinary Risp module `std/date` exports `date-is-weekend` (Saturday or Sunday), `date-start-of-week` (Monday) and `date-first-of-month`. Import the functions you use.

```lisp
(import "std/date" date-start-of-week)
(def monday () ((d Date)) String (date-format (date-start-of-week d)))
```

For the exported-call CLI, use portable values such as `(date "2024-03-02")`, `(i64 +42)` and `(f64 "-0")`. Input also accepts unadorned numeric payloads such as `(i64 9223372036854775807)` and `(f64 2.5)`. The signed integer writer always emits an explicit sign. The float writer uses a quoted decimal, infinity or canonical NaN spelling.

## Verification

Lean proves the exact success condition for checked addition, the lengths of Gregorian years and 400-year cycles, the bounds for day shifts, and that day shifts and differences are inverse on their valid domains. These theorems concern the arithmetic model in [ScriptingScalars.lean](../kernel/lean/ScriptingScalars.lean). Rust tests exercise every day of a 400-year cycle for parser and formatter agreement, century boundaries, integer and floating extremes, and equivalence on selected scripts across interpreted execution and generated native binaries. The source-linked core compiler theorems cover the core language. The scalar implementation and binary64 operations use the shared Rust module in [numbers.rs](../kernel/src/numbers.rs).
