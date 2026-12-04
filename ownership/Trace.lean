import LastUse

namespace Risp.LastUse.Trace

abbrev Located := Nat × Op

structure Event where
  offset : Nat
  root : Nat
  op : String
  retire : String := "none"
  deriving Repr, DecidableEq

/-- A nullary call uses activation 1. The mutable root is allocated first and
each immutable binding gets the next fresh root. Word scopes use no selectors. -/
def observed (offset : Nat) : Op → List Event
  | .borrow => [⟨offset,0,"issue","none"⟩]
  | .read => [⟨offset,0,"load","none"⟩]
  | .touch => [⟨offset,0,"touch","none"⟩]
  | .root => [⟨offset,0,"read","none"⟩]
  | .slot n => [⟨offset,n+1,"read","none"⟩]
  | .write => [⟨offset,0,"exchange","none"⟩, ⟨offset,0,"cleanup","U32"⟩]
  | _ => []

def Event.line (name : String) (e : Event) : String :=
  s!"(event 1 {name} {e.offset} {e.root} () () {e.op} U32 {e.retire})"

/-- Independent legal observed executions, with one successful machine step per opcode. -/
inductive Emits : List Located → State → List Event → UInt32 → Prop where
  | ret (one : s.stack = [result]) : Emits [] s [] result
  | next (stepOK : step i s = some t) (tail : Emits rest t es result) :
      Emits ((pos,i) :: rest) s (observed pos i ++ es) result

def replay : List Located → State → Option (List Event × UInt32)
  | [], s => match s.stack with
             | [w] => some ([],w)
             | _ => none
  | (pos,i)::rest, s => do
      let t ← step i s
      let (es,result) ← replay rest t
      return (observed pos i ++ es,result)

theorem replay_sound (code : List Located) (s : State)
    (h : replay code s = some (es,result)) : Emits code s es result := by
  induction code generalizing s es result with
  | nil =>
    simp only [replay] at h
    split at h
    · rename_i w hw
      cases h
      exact .ret hw
    · contradiction
  | cons i rest ih =>
    obtain ⟨pos,i⟩ := i
    cases hs : step i s with
    | none => simp [replay, hs] at h
    | some t =>
      cases hr : replay rest t with
      | none => simp [replay, hs, hr] at h
      | some pair =>
        obtain ⟨events,w⟩ := pair
        simp [replay, hs, hr] at h
        rcases h with ⟨rfl,rfl⟩
        exact .next hs (ih t hr)

def returned (w : UInt32) := s!"(return (word {w}))"

def validate (name : String) (initial : UInt32) (code : List Located)
    (record : List String) (isPrefix : Bool) : Bool :=
  match replay code {word := initial} with
  | none => false
  | some (events,result) =>
    let complete := events.map (Event.line name) ++ [returned result]
    if isPrefix then record.isPrefixOf complete else record == complete

/-- An accepted trace is the exact printed record of a legal execution or, in
prefix mode, an initial segment of that record. Both modes start from the source
initializer. Corruptions invisible in this observation alphabet are outside the claim. -/
theorem validator_sound (name : String) (initial : UInt32) (code : List Located)
    (record : List String) (isPrefix : Bool) (h : validate name initial code record isPrefix = true) :
    ∃ es w, Emits code {word := initial} es w ∧
      (let complete := es.map (Event.line name) ++ [returned w]
       if isPrefix then record <+: complete else record = complete) := by
  cases hr : replay code {word := initial} with
  | none => simp [validate,hr] at h
  | some pair =>
    obtain ⟨es,w⟩ := pair
    refine ⟨es,w,replay_sound _ _ hr,?_⟩
    cases isPrefix <;> simpa [validate,hr,List.isPrefixOf_iff_prefix] using h

theorem legal_return (h : Emits code s es result) : execute (code.map Prod.snd) s = some result := by
  induction h with
  | ret one => simp [execute, one]
  | next good _ ih => simp [execute,good,ih]

#print axioms validator_sound
#print axioms legal_return

end Risp.LastUse.Trace
