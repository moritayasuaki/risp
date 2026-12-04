import Std

/-! UTF-8 string literals of the host-I/O extension. Only bare source outside
a literal uses the original ASCII grammar. The suffix theorem also applies
when the following source contains delimiters, comments, or more literals. -/
namespace Risp.Strings

def control (c : Char) : Bool :=
  c.toNat < 32 || (127 ≤ c.toNat && c.toNat < 160)

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + n - 10)

private def controlDigits (n : Nat) : List Char :=
  if n < 16 then [hexDigit n] else [hexDigit (n / 16), hexDigit (n % 16)]

private def escape (c : Char) : List Char :=
  if c = '"' then ['\\','"']
  else if c = '\\' then ['\\','\\']
  else if c = '\n' then ['\\','n']
  else if c = '\r' then ['\\','r']
  else if c = '\t' then ['\\','t']
  else if control c then ['\\','u','{'] ++ controlDigits c.toNat ++ ['}']
  else [c]

def encode (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap escape ++ ['"']))

private def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def isHex (c : Char) := (digit c).isSome

private def codepoint (ds : List Char) : Option Char := do
  guard (!ds.isEmpty && ds.length ≤ 6)
  let n ← ds.foldlM (fun acc d => do return 16 * acc + (← digit d)) 0
  guard (n < 0xd800 || (0xe000 ≤ n && n < 0x110000))
  return Char.ofNat n

private def unicode (ds : List Char) : Option (Char × List Char) := do
  let '}' :: tail := ds.dropWhile isHex | none
  return (← codepoint (ds.takeWhile isHex), tail)

private def escaped : List Char → Option (Char × List Char)
  | '"' :: rest => some ('"',rest)
  | '\\' :: rest => some ('\\',rest)
  | 'n' :: rest => some ('\n',rest)
  | 'r' :: rest => some ('\r',rest)
  | 't' :: rest => some ('\t',rest)
  | 'u' :: '{' :: ds => unicode ds
  | _ => none

private def next : List Char → Option (Option Char × List Char)
  | [] => none
  | c :: rest =>
    if c = '"' then some (none,rest)
    else if c = '\\' then (escaped rest).map (fun (x,tail) => (some x,tail))
    else if control c then none
    else some (some c,rest)

-- Short and braced escapes may consume multiple input characters. Each
-- successful iteration consumes at least one. The entire input length is a
-- sufficient loop bound.
private def scan : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | n+1, input => do
    match ← next input with
    | (none,rest) => return ([],rest)
    | (some c,rest) =>
      let (chars,tail) ← scan n rest
      return (c::chars,tail)

def decodePrefix : List Char → Option (String × List Char)
  | '"' :: rest => (scan rest.length rest).map (fun (cs,tail) => (String.ofList cs,tail))
  | _ => none

def decode (source : String) : Option String := do
  let (s,[]) ← decodePrefix source.toList | none
  return s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem controlDigits_valid : ∀ i : Fin 160,
    (controlDigits i.val).all isHex = true ∧
    codepoint (controlDigits i.val) = some (Char.ofNat i.val) := by decide

private theorem unicode_control (c : Char) (ctl : control c = true) (tail : List Char) :
    unicode (controlDigits c.toNat ++ '}' :: tail) = some (c,tail) := by
  have lt : c.toNat < 160 := by
    simp [control] at ctl
    omega
  obtain ⟨digits,point⟩ := controlDigits_valid ⟨c.toNat,lt⟩
  have dx : ∀ x ∈ controlDigits c.toNat, isHex x := List.all_eq_true.mp digits
  simp only [unicode,List.takeWhile_append_of_pos dx,List.dropWhile_append_of_pos dx]
  have stop : isHex '}' = false := rfl
  simp [stop,point]

private theorem next_escape (c : Char) (suffix : List Char) :
    next (escape c ++ suffix) = some (some c,suffix) := by
  unfold escape
  split <;> rename_i quote
  · subst c; rfl
  split <;> rename_i slash
  · subst c; rfl
  split <;> rename_i lf
  · subst c; rfl
  split <;> rename_i cr
  · subst c; rfl
  split <;> rename_i tab
  · subst c; rfl
  split <;> rename_i ctl
  · change (unicode ((controlDigits c.toNat ++ ['}']) ++ suffix)).map _ = _
    rw [List.append_assoc]
    simp [unicode_control c ctl]
  · simp [next,quote,slash,ctl]

private theorem escaped_length (c : Char) : 0 < (escape c).length := by
  unfold escape
  split <;> (repeat' first | split | solve | simp)

private theorem scan_encoded (cs tail : List Char) (n : Nat) (room : cs.length < n) :
    scan n (cs.flatMap escape ++ '"' :: tail) = some (cs,tail) := by
  induction cs generalizing n with
  | nil =>
    cases n with
    | zero => simp at room
    | succ n => rfl
  | cons c cs ih =>
    cases n with
    | zero => simp at room
    | succ n =>
      have rest : cs.length < n := by simpa using room
      simp [scan,List.append_assoc,next_escape,ih n rest]

private theorem room_for_scan (cs : List Char) : cs.length ≤ (cs.flatMap escape).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have := escaped_length c
    omega

theorem prefix_roundtrip (s : String) (following : List Char) :
    decodePrefix ((encode s).toList ++ following) = some (s, following) := by
  simp only [encode,String.toList_ofList,List.cons_append,List.append_assoc,decodePrefix]
  rw [scan_encoded]
  · simp
  · have := room_for_scan s.toList
    simp only [List.length_append,List.length_cons]
    omega

theorem roundtrip (s : String) : decode (encode s) = some s := by
  have h := prefix_roundtrip s []
  simp only [List.append_nil] at h
  simp [decode,h]

theorem encode_injective : Function.Injective encode := by
  intro a b same
  simpa only [roundtrip,Option.some.injEq] using congrArg decode same

#print axioms prefix_roundtrip
#print axioms roundtrip
#print axioms encode_injective
end Risp.Strings
