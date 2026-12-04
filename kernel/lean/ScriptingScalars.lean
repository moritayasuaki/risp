import Std

/-! Pure contracts for signed counts and Gregorian day arithmetic. Dates use the
same zero-based epoch and upper bound as the Rust scalar implementation. -/
namespace ScriptingScalars

def bounded (lo hi n : Int) : Option Int := if lo ≤ n ∧ n ≤ hi then some n else none

theorem bounded_some_iff {lo hi n k : Int} :
    bounded lo hi n = some k ↔ lo ≤ n ∧ n ≤ hi ∧ k = n := by
  unfold bounded
  split <;> simp_all [eq_comm] <;> omega

def checkedI64 (n : Int) : Option Int := bounded (-(2^63)) (2^63 - 1) n

theorem checkedAdd_exact (a b k : Int) :
    checkedI64 (a + b) = some k ↔
      -(2^63) ≤ a + b ∧ a + b ≤ 2^63 - 1 ∧ k = a + b := bounded_some_iff

def daysBeforeYear (year : Int) : Int :=
  let n := year - 1
  n * 365 + n / 4 - n / 100 + n / 400

theorem fourCenturies (year : Int) :
    daysBeforeYear (year + 400) = daysBeforeYear year + 146097 := by
  dsimp [daysBeforeYear]
  omega

theorem yearLength (year : Int) :
    daysBeforeYear (year + 1) - daysBeforeYear year =
      if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 366 else 365 := by
  dsimp [daysBeforeYear]
  split <;> omega

def lastDay : Int := daysBeforeYear 10000 - 1
theorem lastDay_value : lastDay = 3652058 := by decide

def addDays (d offset : Int) : Option Int := bounded 0 lastDay (d + offset)
def daysBetween (start finish : Int) : Int := finish - start

theorem shift_success_iff {d offset out : Int} :
    addDays d offset = some out ↔
      0 ≤ d + offset ∧ d + offset ≤ lastDay ∧ out = d + offset := bounded_some_iff

theorem shift_by_distance (start finish : Int) (lo : 0 ≤ finish) (hi : finish ≤ lastDay) :
    addDays start (daysBetween start finish) = some finish := by
  apply shift_success_iff.mpr
  unfold daysBetween
  omega

theorem distance_of_shift {d offset out : Int} (h : addDays d offset = some out) :
    daysBetween d out = offset := by
  obtain ⟨_, _, h⟩ := shift_success_iff.mp h
  unfold daysBetween
  omega

theorem undo_shift {d offset out : Int} (lo : 0 ≤ d) (hi : d ≤ lastDay)
    (h : addDays d offset = some out) : addDays out (-offset) = some d := by
  obtain ⟨_, _, h⟩ := shift_success_iff.mp h
  apply shift_success_iff.mpr
  omega

/-! Numeric atoms transported by the structural editor. -/
private def unsignedChars : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def decimalDigits (cs : List Char) := !cs.isEmpty && cs.all Char.isDigit

private def floatMantissa (cs : List Char) : Option (List Char × Nat) := do
  match cs.splitOn '.' with
  | [whole] => guard (decimalDigits whole); return (whole, 0)
  | [whole, fraction] =>
    let digits := whole ++ fraction
    guard (decimalDigits digits)
    return (digits, fraction.length)
  | _ => none

/-- Decimal input rounds to finite binary64 strictly below the midpoint
between the largest finite value and 2^1024. Compare its leading digits
directly, avoiding huge powers of ten even for extreme exponents. -/
private def finiteDecimal (digits : List Char) (frac : Nat) (exponent : List Char) : Bool := Id.run do
  let significand := digits.dropWhile (· == '0')
  if significand.isEmpty then return true
  let threshold := (toString (2^1024 - 2^970 : Nat)).toList
  let cap := digits.length + threshold.length + 1
  let magnitude := (unsignedChars exponent).foldl (fun n c => min cap (10*n + (c.toNat - 48))) 0
  let e : Int := if exponent.head? == some '-' then -(magnitude : Int) else magnitude
  let size : Int := (significand.length : Int) - frac + e
  if size != (threshold.length : Int) then return size < (threshold.length : Int)
  let leading := (significand.take threshold.length) ++ List.replicate (threshold.length - significand.length) '0'
  return (String.ofList leading) < (String.ofList threshold)

private def floatAtom (cs : List Char) (suffix : Bool) : Bool := Id.run do
  let (mant, exp) ← match cs.splitOn 'e' with
    | [m] =>
      unless suffix || m.contains '.' do return false
      pure (m, [])
    | [m, e] =>
      unless decimalDigits (unsignedChars e) do return false
      pure (m, e)
    | _ => return false
  let some (digits, frac) := floatMantissa mant | return false
  return finiteDecimal digits frac exp

def numericAtom (s : String) : Bool := Id.run do
  if s.endsWith "i64" || ((s.startsWith "+" || s.startsWith "-") &&
      decimalDigits (unsignedChars s.toList)) then
    let digits := if s.endsWith "i64" then (s.dropEnd 3).toString else s
    let some n := (String.ofList (unsignedChars digits.toList)).toNat? | return false
    return if digits.startsWith "-" then n ≤ 2^63 else n < 2^63
  let suffix := s.endsWith "f64"
  let raw := if suffix then (s.dropEnd 3).toString else s
  let cs := (unsignedChars raw.toList).map Char.toLower
  return floatAtom cs suffix

#guard numericAtom "-9223372036854775808" && !numericAtom "+9223372036854775808"
#guard numericAtom "-1.7976931348623157e308" && !numericAtom "1.7976931348623159e308"
#guard numericAtom ((toString (2^1024 - 2^970 - 1 : Nat)) ++ "f64")
#guard !numericAtom ((toString (2^1024 - 2^970 : Nat)) ++ "f64")
#guard numericAtom "1e-999999999999999999999999999999" && numericAtom "0e999999999999999999999999999999"

end ScriptingScalars
