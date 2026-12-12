import Std

/-!
Lookup on well-formed tables. A row contains a symbol spelling and a 32-bit
word. The linked catalog and app definitions below are regenerated from the
checked Risp trees by tools/verify/models/translate.risp.
-/

namespace Risp.TypedLookup

abbrev Row := String × UInt32

inductive Result where
  | missing
  | found (value : UInt32)
  deriving Repr, DecidableEq

def lookup (key : String) : List Row → Result
  | [] => .missing
  | (k, v) :: rows => if k = key then .found v else lookup key rows

/-- A witness identifies a row with this key and value. Every preceding
row has a different key. -/
def FirstMatch (key : String) (value : UInt32) : List Row → Prop
  | [] => False
  | (k, v) :: rows =>
    (k = key ∧ v = value) ∨ (k ≠ key ∧ FirstMatch key value rows)

theorem lookup_found_iff (key : String) (value : UInt32) (rows : List Row) :
    lookup key rows = .found value ↔ FirstMatch key value rows := by
  induction rows with
  | nil => simp [lookup, FirstMatch]
  | cons head tail ih =>
    rcases head with ⟨k, v⟩
    by_cases hit : k = key
    · simp [lookup, FirstMatch, hit]
    · simp [lookup, FirstMatch, hit, ih]

theorem lookup_missing_iff (key : String) (rows : List Row) :
    lookup key rows = .missing ↔ key ∉ rows.map Prod.fst := by
  induction rows with
  | nil => simp [lookup]
  | cons head tail ih =>
    rcases head with ⟨k, v⟩
    by_cases hit : k = key
    · subst k
      simp [lookup]
    · have miss : key ≠ k := fun eq => hit eq.symm
      simp [lookup, hit, miss, ih, List.mem_cons]

/-- An earlier zero beats a later value for the same key. -/
theorem earlier_zero_wins (key : String) (later : UInt32) (tail : List Row) :
    lookup key ((key, 0) :: (key, later) :: tail) = .found 0 := by
  simp [lookup]

theorem found_zero_distinct_from_missing : Result.found 0 ≠ Result.missing := by
  intro eq
  cases eq

inductive Datum where
  | nil
  | bool (b : Bool)
  | num (n : UInt32)
  | sym (s : String)
  | cons (head tail : Datum)
  deriving Repr

-- BEGIN checked example
def «catalog.entry» (_x0 : String) (_x1 : Datum) : Result :=
  (match _x1 with
  | .nil => (Result.missing)
  | .bool _x2 => (Result.missing)
  | .num _x2 => (Result.missing)
  | .sym _x2 => (Result.missing)
  | .cons _x2 _x3 => (match _x2 with
    | .nil => (Result.missing)
    | .bool _x4 => (Result.missing)
    | .num _x4 => (Result.missing)
    | .sym _x4 => (if (_x0 == _x4) then (match _x3 with
      | .nil => (Result.missing)
      | .bool _x5 => (Result.missing)
      | .num _x5 => (Result.found _x5)
      | .sym _x5 => (Result.missing)
      | .cons _x5 _x6 => (Result.missing)) else (Result.missing))
    | .cons _x4 _x5 => (Result.missing)))

def «catalog.walk» (_x0 : String) (_x1 : Datum) : Result :=
  (match _x1 with
  | .nil => (Result.missing)
  | .bool _x2 => (Result.missing)
  | .num _x2 => (Result.missing)
  | .sym _x2 => (Result.missing)
  | .cons _x2 _x3 => (match («catalog.entry» _x0 _x2) with
    | .missing => («catalog.walk» _x0 _x3)
    | .found _x4 => (Result.found _x4)))

def «catalog.search» (_x0 : String) (_x1 : Datum) : Result :=
  («catalog.walk» _x0 _x1)

def «app.lookup» (_x0 : String) (_x1 : Datum) : Result :=
  («catalog.search» _x0 _x1)

def «app.walk» (_x0 : Result) (_x1 : UInt32) : UInt32 :=
  (match _x0 with
  | .missing => _x1
  | .found _x2 => _x2)

def «app.or-default» (_x0 : String) (_x1 : Datum) (_x2 : UInt32) : UInt32 :=
  («app.walk» («app.lookup» _x0 _x1) _x2)
-- END checked example

def decodeRow : Datum → Option Row
  | .cons (.sym k) (.num n) => some (k, n)
  | _ => none

def decodeRows : Datum → List Row
  | .cons row tail => (decodeRow row).toList ++ decodeRows tail
  | _ => []

def encodeRows : List Row → Datum
  | [] => .nil
  | (k, v) :: tail => .cons (.cons (.sym k) (.num v)) (encodeRows tail)

theorem decode_encode (rows : List Row) : decodeRows (encodeRows rows) = rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih => rcases row with ⟨k, v⟩; simp [encodeRows, decodeRows, decodeRow, ih]

private theorem entry_spec (key : String) (row : Datum) :
    «catalog.entry» key row = lookup key (decodeRow row).toList := by
  cases row with
  | cons label payload =>
    cases label with
    | sym k =>
      by_cases h : key = k
      · subst k; cases payload <;> simp [«catalog.entry», decodeRow, lookup]
      · cases payload <;> simp [«catalog.entry», decodeRow, lookup, h, Ne.symm h]
    | _ => rfl
  | _ => rfl

theorem walk_spec (key : String) (rows : Datum) :
    «catalog.walk» key rows = lookup key (decodeRows rows) := by
  induction rows with
  | cons row tail _ ih =>
    simp only [«catalog.walk», entry_spec, decodeRows, ih]
    cases hr : decodeRow row with
    | none => rfl
    | some kv =>
      rcases kv with ⟨k, n⟩
      by_cases h : k = key <;> simp [lookup, h]
  | _ => rfl

theorem public_lookup (key : String) (rows : Datum) :
    «app.lookup» key rows = lookup key (decodeRows rows) :=
  walk_spec key rows

theorem public_default (key : String) (rows : Datum) (fallback : UInt32) :
    «app.or-default» key rows fallback =
      (match lookup key (decodeRows rows) with
       | .missing => fallback
       | .found n => n) := by
  simp only [«app.or-default», public_lookup, «app.walk»]

#print axioms decode_encode
#print axioms public_lookup
#print axioms public_default
#print axioms lookup_found_iff
#print axioms lookup_missing_iff
#print axioms earlier_zero_wins
#print axioms found_zero_distinct_from_missing

end Risp.TypedLookup
