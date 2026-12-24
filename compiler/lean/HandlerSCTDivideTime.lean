import HandlerSCTDivide

/-!
Time for balanced exact ordering. The two halves have k and k or k+1
variables. Even if every binary assignment led to an unpruned trial,
the total visits grow as at most n² · 4ⁿ for n ≥ 1.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

def workBound (n : Nat) := max 1 (n^2 * 4^n)

private theorem nonzero {k : Nat} (h : 0 < k) : workBound k = k^2 * 4^k :=
  Nat.max_eq_right (Nat.mul_pos (Nat.pow_pos h) (Nat.pow_pos (by decide)))

private theorem pair_pow (k : Nat) : 4^(k+k) = 2^(k+k) * 4^k := by
  rw [Nat.pow_add,← Nat.two_mul, Nat.pow_mul]

private theorem even_bound (k : Nat) (h : 0 < k) :
    2^(k+k) * (2 + workBound k + workBound k) ≤ workBound (k+k) := by
  rw [nonzero h,nonzero (show 0 < k+k by omega),pair_pow,
    Nat.mul_left_comm ((k+k)^2)]
  apply Nat.mul_le_mul_left
  have pos := Nat.pow_pos (n := 2) h
  have gap : 2 + k^2 + k^2 ≤ (k+k)^2 := by grind
  have scaled := Nat.mul_le_mul_right (4^k) gap
  rw [Nat.add_mul,Nat.add_mul] at scaled
  have : 0 < 4^k := Nat.pow_pos (by decide)
  omega

private theorem odd_bound (k : Nat) (h : 0 < k) :
    2^(k+k+1) * (2 + workBound k + workBound (k+1)) ≤ workBound (k+k+1) := by
  have power : 4^(k+k+1) = 2^(k+k+1) * (2*4^k) := by
    rw [Nat.pow_succ,Nat.pow_succ,pair_pow]
    grind
  rw [nonzero h,nonzero (Nat.succ_pos _),nonzero (Nat.succ_pos _),power,
    Nat.mul_left_comm ((k+k+1)^2),← Nat.mul_assoc ((k+k+1)^2)]
  apply Nat.mul_le_mul_left
  have pos := Nat.pow_pos (n := 2) h
  have gap : 1 + k^2 + (k+1)^2 * 4 ≤ (k+k+1)^2 * 2 := by grind
  have scaled := Nat.mul_le_mul_right (4^k) gap
  rw [Nat.add_mul,Nat.add_mul] at scaled
  rw [Nat.pow_succ 4,Nat.mul_comm (4^k) 4,← Nat.mul_assoc ((k+1)^2)]
  have : 4 ≤ 4^k := Nat.pow_le_pow_right (by decide : 0 < 4) h
  omega

/-- A completed allocation can add one trial and at most two
recursive searches to the incoming counter. -/
private theorem trial_bound {search : Solver}
    (ih : ∀ ds xs limit, (search ds xs limit).work ≤ workBound xs.length)
    (ds : List BDD) (l r : List Var) (old : Report) :
    (trial search ds l r old).work ≤ old.work + (1 + workBound l.length + workBound r.length) := by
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

private theorem recurrence (n : Nat) (h : 2 ≤ n) :
    1 + 2^n * (1 + workBound (n/2) + workBound (n-n/2)) ≤ workBound n := by
  apply Nat.le_trans (m := 2^n * (2 + workBound (n/2) + workBound (n-n/2)))
  · have := Nat.two_pow_pos n
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_two]
    omega
  let k := n / 2
  have hk : 0 < k := by unfold k; omega
  change 2^n * (2 + workBound k + workBound (n-k)) ≤ workBound n
  rcases (show n = k+k ∨ n = k+k+1 by unfold k; omega) with even | odd
  · rw [show n-k = k by omega,even]
    exact even_bound k hk
  · rw [show n-k = k+1 by omega,odd]
    exact odd_bound k hk

theorem run_work (fuel : Nat) (ds : List BDD) (xs : List Var) (limit : Nat) :
    (run fuel ds xs limit).work ≤ workBound xs.length := by
  induction fuel generalizing ds xs limit with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    simp only [run]
    split
    · exact Nat.le_max_left _ _
    match xs with
    | [] => exact Nat.le_max_left _ _
    | [v] =>
      simp only
      split <;> exact Nat.le_max_left _ _
    | v :: w :: vs =>
      let all := v :: w :: vs
      refine Nat.le_trans ?_ (recurrence all.length (by simp [all]))
      simp only [halves_eq]
      apply splits_bound all (all.length/2) (trial (run n) ds)
        (stop limit ds.length) Report.work
      intro l r perm len old
      have sum := perm.length_eq
      rw [List.length_append] at sum
      have right : r.length = all.length - all.length/2 := by omega
      simpa only [len,right] using trial_bound ih ds l r old

theorem solve_work (ds : List BDD) (xs : List Var) :
    (solve ds xs).work ≤ workBound xs.length :=
  run_work _ _ _ _

#print axioms run_work
#print axioms solve_work
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
