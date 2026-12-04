import Std

namespace Risp.Editor.Search

inductive Verdict (α : Type) where
  | unknown
  | impossible
  | unique (answer : α)
  | multiple (first second : α)
  deriving Repr, DecidableEq

/-- The enumerator retains the selected answers from checked completions. The
    flag accounts for unvisited substitutions and inconclusive kernel calls. -/
def classify [DecidableEq α] (witnesses : List α) (unfinished : Bool) : Verdict α :=
  match witnesses with
  | [] => if unfinished then .unknown else .impossible
  | a :: rest =>
    match rest.find? (fun b => decide (b ≠ a)) with
    | some b => .multiple a b
    | none => if unfinished then .unknown else .unique a

/-- The admitted answers are a set. Repeated occurrences of a candidate, or
    different completions producing it, have the same membership. -/
structure Evidence (witnesses : List α) (unfinished : Bool) (admitted : α → Prop) : Prop where
  accepts : ∀ a ∈ witnesses, admitted a
  covers : unfinished = false → ∀ a, admitted a → a ∈ witnesses

def Sound (admitted : α → Prop) : Verdict α → Prop
  | .unknown => True
  | .impossible => ∀ x, ¬admitted x
  | .unique a => admitted a ∧ ∀ x, admitted x → x = a
  | .multiple a b => admitted a ∧ admitted b ∧ a ≠ b

theorem classify_sound [DecidableEq α] (e : Evidence xs pending accepts) :
    Sound accepts (classify (α := α) xs pending) := by
  cases xs with
  | nil =>
    cases pending with
    | true => trivial
    | false =>
      intro x accepted
      simpa using e.covers rfl x accepted
  | cons a rest =>
    cases found : rest.find? (fun b => decide (b ≠ a)) with
    | some b =>
      simp only [classify,found,Sound]
      have passes : decide (b ≠ a) = true := List.find?_some (p := fun x => decide (x ≠ a)) found
      have other := of_decide_eq_true passes
      exact ⟨e.accepts a (by simp), e.accepts b (by simp [List.mem_of_find?_eq_some found]), other.symm⟩
    | none =>
      cases pending with
      | true => simp only [classify,found,if_true,Sound]
      | false =>
        simp only [classify,found,Bool.false_eq_true,if_false,Sound]
        refine ⟨e.accepts a (by simp),?_⟩
        intro x hx
        rcases List.mem_cons.mp (e.covers rfl x hx) with same | later
        · exact same
        · have all := List.find?_eq_none.mp found x later
          simpa using all

theorem exhausted_decides [DecidableEq α] (xs : List α) : classify xs false ≠ .unknown := by
  cases xs with
  | nil => simp [classify]
  | cons a as => simp only [classify]; split <;> simp

theorem pending_never_unique [DecidableEq α] (xs : List α) (answer : α) :
    classify xs true ≠ .unique answer ∧ classify xs true ≠ .impossible := by
  cases xs with
  | nil => simp [classify]
  | cons a as => simp only [classify]; split <;> simp

/-- Each probe is the outcome of checking one complete substitution, in
    Cartesian product order. None denotes an inconclusive kernel invocation. -/
def answersFrom (answer : Nat → α) : Nat → List (Option Bool) → List α
  | _, [] => []
  | i, some true :: tail => answer i :: answersFrom answer (i+1) tail
  | i, _ :: tail => answersFrom answer (i+1) tail

private theorem mem_answers (answer : Nat → α) (i : Nat) (xs : List (Option Bool)) (a : α) :
    a ∈ answersFrom answer i xs ↔ ∃ k, xs[k]? = some (some true) ∧ answer (i+k) = a := by
  induction xs generalizing i with
  | nil => simp [answersFrom]
  | cons x rest ih =>
    have right : (∃ k, (x :: rest)[k]? = some (some true) ∧ answer (i+k) = a) ↔
        (x = some true ∧ answer i = a) ∨ a ∈ answersFrom answer (i+1) rest := by
      rw [ih]
      constructor
      · rintro ⟨k, checked, key⟩
        cases k with
        | zero => exact Or.inl ⟨by simpa using checked,by simpa using key⟩
        | succ k => exact Or.inr ⟨k,by simpa using checked,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using key⟩
      · rintro (⟨hx,eq⟩ | ⟨k,checked,key⟩)
        · exact ⟨0,by simp [hx],by simpa using eq⟩
        · exact ⟨k+1,by simpa using checked,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using key⟩
    rw [right]
    cases x with
    | none => simp [answersFrom]
    | some b => cases b <;> simp [answersFrom,eq_comm]

def report [DecidableEq α] (size : Nat) (answer : Nat → α) (probes : List (Option Bool)) : Verdict α :=
  classify (answersFrom answer 0 probes) (decide (probes.length < size) || probes.contains none)

/-- Only the answers to actual kernel queries are external premises. The
    checker derives coverage and unknowns directly from the observed prefix. -/
theorem report_sound [DecidableEq α] {probes : List (Option Bool)} {accepts : Nat → Prop}
    {answer : Nat → α} (within : probes.length ≤ size)
    (faithful : ∀ (i : Nat) (b : Bool), probes[i]? = some (some b) → (accepts i ↔ b = true)) :
    Sound (fun a => ∃ i, i < size ∧ accepts i ∧ answer i = a)
      (report (α := α) size answer probes) := by
  apply classify_sound
  constructor
  · intro a mem
    obtain ⟨i,ok,eq⟩ := (mem_answers ..).mp mem
    have valid := List.getElem?_eq_some_iff.mp ok
    exact ⟨i,Nat.lt_of_lt_of_le valid.1 within,(faithful i true ok).mpr rfl,by simpa using eq⟩
  · intro complete a admitted
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,List.contains_eq_mem] at complete
    obtain ⟨i,hi,yes,eq⟩ := admitted
    have bound : i < probes.length := by omega
    have seen := List.getElem?_eq_getElem bound
    cases status : probes[i] with
    | none =>
      have missing : (none : Option Bool) ∈ probes := status ▸ List.getElem_mem bound
      simp [missing] at complete
    | some b =>
      have observed := seen.trans (congrArg some status)
      have accepted := (faithful i b observed).mp yes
      subst b
      exact (mem_answers ..).mpr ⟨i,observed,by simpa using eq⟩

/-- Rightmost domains vary fastest. Arguments before the selected hole share
    the same contiguous block of rows. -/
def projected (choices : Array String) (stride i : Nat) : String :=
  choices[(i / stride) % choices.size]?.getD ""

theorem projected_rank (choices : Array String) (before slot stride suffix : Nat)
    (valid : slot < choices.size) (inBlock : suffix < stride) :
    projected choices stride ((before * choices.size + slot) * stride + suffix) = choices[slot] := by
  unfold projected
  have positive : 0 < stride := by omega
  rw [Nat.add_comm _ suffix, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt inBlock,
      Nat.zero_add, Nat.mul_add_mod', Nat.mod_eq_of_lt valid]
  simp [valid]

#print axioms projected_rank
#print axioms report_sound
#print axioms classify_sound
#print axioms exhausted_decides
#print axioms pending_never_unique
end Risp.Editor.Search
