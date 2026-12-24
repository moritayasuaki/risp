import HandlerSCTDivideTime

/-!
Only completed midpoint allocations run a trial. The largest entry
in row four of Pascal's triangle is 6 out of 16. This fraction never
increases, which leaves enough room for the two recursive calls even
when the larger half has one extra variable.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

private theorem fraction (n k : Nat) (h : 4 ≤ n) : 8 * choices n k ≤ 3 * 2^n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing k with
  | zero =>
    by_cases hk : 4 < k
    · rw [choices_zero _ _ hk]; decide
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    cases k with
    | zero =>
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 4+d by omega)
      rw [choices]
      omega
    | succ k =>
      rw [choices]
      have a := ih k (by omega)
      have b := ih (k+1) (by omega)
      omega

private theorem visits (xs : List Var) (k : Nat) (visit : List Var → List Var → Report → Report)
    (init : Report) (b : Nat)
    (step : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a, (visit l r a).work ≤ a.work + b) :
    (splits xs k visit init).work ≤ init.work + choices xs.length k * b := by
  induction xs generalizing k visit init with
  | nil =>
    cases k with
    | zero => simpa [splits,choices] using step [] [] .rfl rfl init
    | succ => exact Nat.le_add_right _ _
  | cons x xs ih =>
    cases k with
    | zero => simpa [splits,choices] using step [] _ .rfl rfl init
    | succ k =>
      let left := fun l r => visit (x :: l) r
      let right := fun l r => visit l (x :: r)
      have first := ih k left init fun l r p e =>
        step (x :: l) r (p.cons x) (congrArg Nat.succ e)
      have second := ih (k+1) right (splits xs k left init) fun l r p e =>
        step l (x :: r) (List.perm_middle.trans (p.cons x)) e
      rw [splits,List.length_cons,choices,Nat.add_mul,← Nat.add_assoc]
      exact Nat.le_trans second (Nat.add_le_add_right first _)

private def budget (n : Nat) := if n ≤ 1 then 1 else 4^n / 2

private theorem recurrence_four (n : Nat) (h : 2 ≤ n) :
    1 + choices n (n/2) * (1 + budget (n/2) + budget (n-n/2)) ≤ budget n := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl|rfl|large
  · decide
  · decide
  rw [budget,if_neg (by omega),budget,if_neg (by omega),budget,if_neg (by omega)]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
  rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  have eight : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ n by omega)
  refine Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.add_le_add eight
    (Nat.mul_le_mul_right _ (fraction n (n/2) large)))) ?_
  rw [Nat.mul_comm 3, Nat.mul_assoc, Nat.add_comm (2^n), ← Nat.mul_succ,Nat.mul_assoc]
  let k := n/2
  have enough : 16 ≤ 4^k := Nat.pow_le_pow_right (by decide : 0 < 4)
    (show 2 ≤ k by unfold k; omega)
  change 2^n * ((3 * (1 + 4^k / 2 + 4^(n-k) / 2) + 1) * 2) ≤ 8 * 4^n
  have pair : 4^(k+k) = 2^(k+k) * 4^k := by
    rw [Nat.pow_add, ← Nat.two_mul, Nat.pow_mul]
  rcases (show n = k+k ∨ n = k+k+1 by unfold k; omega) with even | odd
  · rw [show n-k = k by omega,even,pair,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    omega
  · have power : 4^(k+k+1) = 2^(k+k+1) * (2*4^k) := by
      rw [Nat.pow_succ,Nat.pow_succ,pair]
      grind
    rw [show n-k = k+1 by omega,odd,power,Nat.mul_left_comm 8, Nat.pow_succ 4 k]
    apply Nat.mul_le_mul_left
    omega

private theorem trial_four {search : Solver}
    (ih : ∀ ds xs limit, (search ds xs limit).work ≤ budget xs.length)
    (ds : List BDD) (l r : List Var) (old : Report) :
    (trial search ds l r old).work ≤ old.work + (1 + budget l.length + budget r.length) := by
  simp only [trial]
  split
  · simp only; omega
  have left := ih ds l (old.price - r.length)
  split
  · simp only; omega
  let a := search ds l (old.price - r.length)
  have right := ih a.rest r (old.price - a.price)
  unfold a at right
  simp only
  omega

private theorem one_budget (n : Nat) : 1 ≤ budget n := by
  unfold budget
  split
  · exact Nat.le_refl _
  · have : 4 ≤ 4^n := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ n)
    omega

private theorem run_budget (fuel : Nat) (ds : List BDD) (xs : List Var) (limit : Nat) :
    (run fuel ds xs limit).work ≤ budget xs.length := by
  induction fuel generalizing ds xs limit with
  | zero => exact one_budget _
  | succ n ih =>
    simp only [run]
    split
    · exact one_budget _
    match xs with
    | [] => exact one_budget _
    | [v] =>
      simp only
      split <;> exact one_budget _
    | v :: w :: vs =>
      let all := v :: w :: vs
      simp only [halves_eq]
      refine Nat.le_trans ?_ (recurrence_four all.length (by simp [all]))
      apply visits all (all.length/2) (trial (run n) ds) (stop limit ds.length)
      intro l r perm len old
      have sum := perm.length_eq
      rw [List.length_append] at sum
      have right : r.length = all.length - all.length/2 := by omega
      simpa only [len,right] using trial_four ih ds l r old

/-- The work counter measures solver calls and completed midpoint trials. -/
theorem solve_four (ds : List BDD) (xs : List Var) :
    (solve ds xs).work ≤ 4^xs.length := by
  refine Nat.le_trans (run_budget (xs.length+1) ds xs (count ds)) ?_
  unfold budget
  split
  · exact Nat.pow_pos (by decide)
  · exact Nat.div_le_self _ _

theorem solve_four_nonempty (ds : List BDD) (xs : List Var) (pos : 0 < xs.length) :
    2 * (solve ds xs).work ≤ 4^xs.length := by
  have work : (solve ds xs).work ≤ budget xs.length := run_budget ..
  have : 4 ≤ 4^xs.length := Nat.pow_le_pow_right (by decide : 0 < 4) pos
  unfold budget at work
  split at work <;> omega

#print axioms solve_four_nonempty
#print axioms solve_four
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
