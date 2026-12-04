import Std

/-! Finite closure for effect inference. Every nonterminal round moves at
least one fact out of the pending list. Thus the number of possible facts
bounds the rounds required, even when propagation follows cycles. -/
namespace Risp.IOEffectClosure

private def waves [BEq α] (step : List α → List α) : Nat → List α → List α → List α
  | 0, known, _ => known
  | budget+1, known, pending =>
    let proposals := step known
    let (added, rest) := pending.partition proposals.contains
    if added.isEmpty then known else waves step budget (added ++ known) rest

def solve [BEq α] (possible : List α) (step : List α → List α) : List α :=
  waves step possible.length [] possible

section
variable [BEq α] [LawfulBEq α] (step : List α → List α) (possible : List α)

private theorem waves_closed (inRange : ∀ known, step known ⊆ possible)
    (budget : Nat) (known pending : List α) (room : pending.length ≤ budget)
    (covers : possible ⊆ known ++ pending) :
    step (waves step budget known pending) ⊆ waves step budget known pending := by
  induction budget generalizing known pending with
  | zero =>
    have emp : pending = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [waves, emp] using (inRange known).trans covers
  | succ b ih =>
    simp only [waves, List.partition_eq_filter_filter]
    split
    next noAdds =>
      intro fact hf
      have options := List.mem_append.mp (covers (inRange known hf))
      obtain old | waiting := options
      · exact old
      · have added := List.mem_filter.mpr ⟨waiting,List.contains_iff_mem.mpr hf⟩
        simp_all
    next adds =>
      apply ih
      · have growth : ∃ x ∈ pending, (step known).contains x = true := by
          apply List.length_filter_pos_iff.mp
          exact Nat.pos_of_ne_zero
            (fun h => adds (List.isEmpty_iff_length_eq_zero.mpr h))
        have shorter := (List.length_filter_lt_length_iff_exists
          (p := fun x => !(step known).contains x) (l := pending)).mpr (by simpa using growth)
        change (pending.filter (fun x => !(step known).contains x)).length ≤ b
        omega
      · intro x hx
        obtain old | waiting := List.mem_append.mp (covers hx)
        · simp [old]
        · by_cases hit : x ∈ step known
          · simp [List.mem_filter,waiting,hit]
          · simp [List.mem_filter,waiting,hit]

theorem closed (inRange : ∀ known, step known ⊆ possible) :
    step (solve possible step) ⊆ solve possible step :=
  waves_closed step possible inRange _ [] possible (by simp) (by simp)

private theorem waves_least (invariant : α → Prop)
    (stepOk : ∀ facts, (∀ x ∈ facts, invariant x) → ∀ x ∈ step facts, invariant x)
    (budget : Nat) (known pending : List α) (knownOk : ∀ x ∈ known, invariant x) :
    ∀ x ∈ waves step budget known pending, invariant x := by
  induction budget generalizing known pending with
  | zero => exact knownOk
  | succ b ih =>
    simp only [waves, List.partition_eq_filter_filter]
    split
    · exact knownOk
    · apply ih
      intro x hx
      obtain fresh | old := List.mem_append.mp hx
      · exact stepOk _ knownOk _ (List.contains_iff_mem.mp (List.mem_filter.mp fresh).2)
      · exact knownOk _ old

/-- Facts in the solution satisfy every invariant closed under one derivation
round. Combined with closure, this yields the least closed effect assignment. -/
theorem least (invariant : α → Prop)
    (stepOk : ∀ facts, (∀ x ∈ facts, invariant x) → ∀ x ∈ step facts, invariant x) :
    ∀ x ∈ solve possible step, invariant x :=
  waves_least step invariant stepOk _ [] possible (by simp)

end
end Risp.IOEffectClosure
