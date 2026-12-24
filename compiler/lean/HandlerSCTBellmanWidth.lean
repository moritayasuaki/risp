import HandlerSCTBellmanLevels

/-!
The rolling table uses at most one entry for each sublist of a given
length. The cover below is a counting witness only. The search streams
the keys instead of materializing this list.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman

open Space

/-- A proof-only witness for bounds on the number of keys at a given
rank. The executable iterator never builds this list of sublists. -/
theorem level_keys (xs : List Var) (k : Nat) (le : k ≤ xs.length) :
    ∃ keys : List (List Var), keys.length ≤ Space.choices xs.length k ∧
      ∀ ys, ys.Sublist xs → ys.length = k → ys ∈ keys := by
  let visit := fun (ys _ : List Var) (keys : List (List Var)) => ys :: keys
  have all := level_spec xs k le visit [] (fun _ => True) (fun ys keys => ys ∈ keys) trivial
    (fun _ _ _ _ _ _ _ => ⟨trivial,List.mem_cons_self,fun _ => List.mem_cons_of_mem _⟩)
  refine ⟨_,?_,all.2.2⟩
  simpa only [List.length_nil,Nat.zero_add] using
    level_bound xs k le visit [] List.length (fun _ _ _ => Nat.le_refl _)

private theorem positive (n k : Nat) (h : k ≤ n) : 1 ≤ choices n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    decide
  | succ n ih =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      rw [choices]
      exact Nat.le_trans (ih k (by omega)) (Nat.le_add_right ..)

/-- Moving closer to the middle of a row of Pascal's triangle can
only increase its entry. Compare the two summands in opposite order
so that the comparison also covers ties across the midpoint. -/
private theorem closer (n i j : Nat)
    (h : i ≤ j ∧ i+j ≤ n ∨ j ≤ i ∧ n ≤ i+j) : choices n i ≤ choices n j := by
  induction n generalizing i j with
  | zero => cases i <;> cases j <;> simp [choices] <;> omega
  | succ n ih =>
    by_cases same : i = j
    · exact Nat.le_of_eq (congrArg _ same)
    cases i with
    | zero => exact positive _ _ (by omega)
    | succ i =>
      cases j with
      | zero =>
        rw [choices.eq_3 n i,choices_zero n (i+1) (by omega),Nat.add_zero]
        simpa only [choices.eq_1] using ih i 0 (by omega)
      | succ j =>
        rw [choices,choices,Nat.add_comm (choices n j)]
        exact Nat.add_le_add (ih i (j+1) (by omega)) (ih (i+1) j (by omega))

theorem middle (n k : Nat) : choices n k ≤ choices n (n/2) :=
  closer n k (n/2) (by omega)

theorem incidence (n k : Nat) :
    (n+1) * choices n k = (k+1) * choices (n+1) (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choices]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [choices,Nat.mul_one] at h ⊢
      omega
    | succ k =>
      rw [choices.eq_3 n k,choices.eq_3 (n+1) (k+1),Nat.mul_add _ (choices (n+1) (k+1)),
        ← ih (k+1),Nat.succ_mul (n+1),Nat.mul_add,Nat.succ_mul (k+1),← ih k,
        choices.eq_3 n k]
      omega

/-- k test references per key, summed over all possible keys at rank k. -/
theorem key_width (n k : Nat) :
    k * choices n k ≤ n * choices (n-1) ((n-1)/2) := by
  cases n with
  | zero => cases k <;> simp [choices]
  | succ n =>
    cases k with
    | zero => simp
    | succ k =>
      rw [← incidence,Nat.succ_sub_one]
      exact Nat.mul_le_mul_left _ (middle ..)

#print axioms key_width
#print axioms level_keys
#print axioms middle

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman
