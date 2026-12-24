import HandlerSCTAdaptive

/-!
A lower bound for the existing balanced solver. Whenever the final
cost is strictly greater than the number of tests, each top-level
partition starts a left search above its length bound. Every such
search visits all its own midpoint partitions, even if it subsequently
discovers an order attaining the bound.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

/-- Run the invariant backwards. A strict final price implies that
all the earlier incumbents were also strictly above the threshold. -/
private theorem visits_lower (xs : List Var) (k : Nat)
    (visit : List Var → List Var → Report → Report) (init : Report)
    (P : Report → Prop) (b : Nat)
    (step : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a,
      P (visit l r a) → P a ∧ a.work + b ≤ (visit l r a).work)
    (done : P (splits xs k visit init)) :
    P init ∧ init.work + choices xs.length k * b ≤ (splits xs k visit init).work := by
  induction xs generalizing k visit init with
  | nil =>
    cases k with
    | zero => simpa [splits,choices] using step [] [] .rfl rfl init done
    | succ => simpa [splits,choices] using done
  | cons x xs ih =>
    cases k with
    | zero => simpa [splits,choices] using step [] _ .rfl rfl init done
    | succ k =>
      let left := fun l r => visit (x :: l) r
      let right := fun l r => visit l (x :: r)
      obtain ⟨mid,second⟩ := ih (k+1) right (splits xs k left init)
        (fun l r p e => step l (x :: r) (List.perm_middle.trans (p.cons x)) e) done
      obtain ⟨start,first⟩ := ih k left init (fun l r p e =>
        step (x :: l) r (p.cons x) (congrArg Nat.succ e)) mid
      rw [splits,List.length_cons,choices,Nat.add_mul,← Nat.add_assoc]
      exact ⟨start,Nat.le_trans (Nat.add_le_add_right first _) second⟩

private theorem one_level (fuel : Nat) (ds : List BDD) (xs : List Var) (limit : Nat)
    (size : 2 ≤ xs.length) (room : xs.length < limit) :
    1 + choices xs.length (xs.length/2) ≤ (run (fuel+1) ds xs limit).work := by
  match xs with
  | [] | [_] => simp at size
  | x :: y :: vs =>
    let all := x :: y :: vs
    rw [run]
    simp only [if_neg (Nat.not_le_of_gt room),halves_eq]
    have out := visits_lower all (all.length/2) (trial (run fuel) ds)
      (stop limit ds.length) (fun _ => True) 1 (by
        intro l r _ _ old _
        refine ⟨trivial,?_⟩
        simp only [trial]
        split
        · exact Nat.le_refl _
        split <;> simp only <;> omega) trivial
    simpa only [Nat.mul_one,stop] using out.2

/-- Two midpoint layers give a product of central binomial coefficients.
This argument does not assume that the left searches fail to improve. -/
theorem run_two_levels (fuel : Nat) (ds : List BDD) (xs : List Var) (limit : Nat)
    (size : 4 ≤ xs.length) (high : xs.length < (run (fuel+2) ds xs limit).price) :
    let k := xs.length/2
    1 + choices xs.length k * (2 + choices k (k/2)) ≤ (run (fuel+2) ds xs limit).work := by
  match xs with
  | [] | [_] => simp at size
  | x :: y :: vs =>
    let all := x :: y :: vs
    let k := all.length/2
    rw [run] at high ⊢
    dsimp only at high ⊢
    split at high
    · simp only [stop] at high
      omega
    · rename_i room
      simp only [room,if_false,halves_eq] at high ⊢
      have out := visits_lower all k (trial (run (fuel+1)) ds)
          (stop limit ds.length) (fun a => all.length < a.price)
          (2 + choices k (k/2)) (by
        intro l r p len old h
        have sum := p.length_eq
        rw [List.length_append] at sum
        have large : 4 ≤ all.length := size
        have half : 2 ≤ l.length := by unfold k at len; omega
        simp only [trial] at h ⊢
        split
        · rename_i tight
          rw [if_pos tight] at h
          simp only at h
          omega
        · rename_i enough
          rw [if_neg enough] at h
          have child := one_level fuel ds l (old.price-r.length) half (by omega)
          rw [len] at child
          split
          · simp only
            omega
          · simp only
            omega) high
      exact out.2

theorem solve_two_levels {ds : List BDD} {xs : List Var}
    (size : 4 ≤ xs.length) (high : xs.length < (solve ds xs).cost) :
    let k := xs.length/2
    1 + choices xs.length k * (2 + choices k (k/2)) ≤ (solve ds xs).work := by
  have fuel : xs.length + 1 = (xs.length-1) + 2 := by omega
  simp only [solve,fuel] at high ⊢
  exact run_two_levels _ _ _ _ size high

private theorem central_step (n : Nat) :
    (n+1) * choices n (n/2) = (n/2+1) * choices (n+1) ((n+1)/2) := by
  by_cases odd : (n+1)/2 = n/2+1
  · rw [odd,Bellman.incidence]
  have even : n = n/2 + n/2 := by omega
  rw [show (n+1)/2 = n/2 by omega]
  generalize n/2 = k at *
  cases k with
  | zero => subst n; decide
  | succ k =>
    have a := Bellman.incidence n k
    rw [choices.eq_3 n k] at a ⊢
    rw [Nat.mul_add] at a
    rw [show n+1 = (k+1) + (k+1+1) by omega,Nat.add_mul] at a ⊢
    rw [Nat.mul_add]
    omega

/-- The central coefficient is at least the average coefficient. -/
theorem central_lower (n : Nat) : 2^n ≤ (n+1) * choices n (n/2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    apply Nat.le_trans (Nat.add_le_add ih ih)
    rw [central_step,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem solve_work_lower {ds : List BDD} {xs : List Var}
    (size : 4 ≤ xs.length) (high : xs.length < (solve ds xs).cost) :
    let n := xs.length
    let k := n/2
    2^(n+k) ≤ ((n+1) * (k+1)) * (solve ds xs).work := by
  intro n k
  have le := solve_two_levels size high
  have prod : choices n k * choices k (k/2) ≤ (solve ds xs).work := by
    apply Nat.le_trans _ le
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  rw [Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul (central_lower n) (central_lower k))
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ prod

private theorem run_wide {ds : List BDD} {xs tail : List Var} {fuel limit : Nat}
    (h : Live ds (xs ++ tail)) (wide : ∀ v ∈ xs, 2 ≤ (ds.filter (active v)).length)
    (nonempty : 0 < xs.length) (room : xs.length < limit) (enough : xs.length < fuel) :
    xs.length < (run fuel ds xs limit).price := by
  by_cases pass : (run fuel ds xs limit).price < limit
  · obtain ⟨p,eq,_⟩ := (run_correct fuel enough h limit).1.2 pass
    rw [eq]
    generalize (run fuel ds xs limit).order = order at p ⊢
    cases order with
    | nil => simp [← p.length_eq] at nonempty
    | cons v vs =>
      have first := wide v (p.subset List.mem_cons_self)
      have remaining := segment_lower (xs := vs) (tail := tail)
        (h.perm (p.append_right tail)).step
      rw [← p.length_eq]
      simp only [List.length_cons,Problem.cost,problem_step]
      omega
  · exact Nat.lt_of_lt_of_le room (Nat.le_of_not_gt pass)

/-- If every first test already costs two decisions, the length
lower bound can never be attained by a nonempty order. -/
theorem solve_wide {ds : List BDD} {xs : List Var}
    (h : Live ds xs) (wide : ∀ v ∈ xs, 2 ≤ (ds.filter (active v)).length)
    (nonempty : 0 < xs.length) (room : xs.length < count ds) :
    xs.length < (solve ds xs).cost :=
  run_wide (tail := []) (by simpa using h) wide nonempty room (Nat.lt_succ_self _)

/-- A lower bound counting only calls obtained by taking the left
half at every split, for a component with 2^k tests. -/
private def leftCalls : Nat → Nat
  | 0 => 1
  | k+1 => choices (2^(k+1)) (2^(k+1)/2) * leftCalls k

private theorem run_deep {ds : List BDD} {xs tail : List Var} {fuel limit k : Nat}
    (h : Live ds (xs ++ tail)) (wide : ∀ v ∈ xs, 2 ≤ (ds.filter (active v)).length)
    (len : xs.length = 2^k) (room : xs.length < limit) (enough : xs.length < fuel) :
    leftCalls k ≤ (run fuel ds xs limit).work := by
  induction k generalizing xs tail limit fuel with
  | zero =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [run,if_neg (Nat.not_le_of_gt room),leftCalls]
      split <;> exact Nat.le_refl _
  | succ k ih =>
    have half : xs.length/2 = 2^k := by
      rw [len,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have small : 0 < 2^k := Nat.pow_pos (by decide)
    have many : 2 ≤ xs.length := by omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      have high := run_wide h wide (by omega) room enough
      match xs with
      | [] | [_] => simp at many
      | x :: y :: vs =>
        let all := x :: y :: vs
        rw [run] at high ⊢
        simp only [if_neg (Nat.not_le_of_gt room),halves_eq] at high ⊢
        have out := visits_lower all (all.length/2) (trial (run fuel) ds)
            (stop limit ds.length) (fun a => all.length < a.price) (leftCalls k) (by
          intro l r p size old after
          have sum := p.length_eq
          rw [List.length_append] at sum
          have smaller : l.length = 2^k := size.trans half
          have live : Live ds (l ++ (r ++ tail)) := by
            rw [← List.append_assoc]
            exact h.perm (p.append_right tail)
          have width : ∀ v ∈ l, 2 ≤ (ds.filter (active v)).length := fun v mem =>
            wide v (p.subset (List.mem_append_left _ mem))
          have enough' : all.length < fuel+1 := enough
          have bound : 2 ≤ all.length := many
          simp only [trial] at after ⊢
          split
          · rename_i tight
            rw [if_pos tight] at after
            simp only at after
            omega
          · rename_i openCap
            rw [if_neg openCap] at after
            have child := ih (fuel := fuel) (limit := old.price-r.length) live width
              smaller (by omega) (by omega)
            split <;> simp only <;> omega) high
        rw [leftCalls,← len]
        exact Nat.le_trans (Nat.le_add_left ..) out.2

private theorem leftCalls_bound (k : Nat) :
    4^(2^k) ≤ 2^((k+2)^2) * leftCalls k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step : 4^(2^(k+1)) = 2^(2^(k+1)) * 4^(2^k) := by
      rw [Nat.pow_succ 2 k,Nat.mul_two,Nat.pow_add 4]
      have eq : 2^(2^k + 2^k) = 4^(2^k) := by
        rw [← Nat.two_mul,Nat.pow_mul]
      rw [eq]
    have factor : (2^(k+1)+1) * 2^((k+2)^2) ≤ 2^((k+1+2)^2) := by
      have le : 2^(k+1)+1 ≤ 2^(k+2) := by
        have pos : 0 < 2^(k+1) := Nat.pow_pos (by decide)
        rw [Nat.pow_succ 2 (k+1)]
        omega
      apply Nat.le_trans (Nat.mul_le_mul_right _ le)
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      omega
    rw [step,leftCalls]
    apply Nat.le_trans (Nat.mul_le_mul (central_lower _) ih)
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul_right _ factor

/-- For a power-of-two support, if every first test incurs at least
two charges, all left subproblems recursively enumerate their midpoint
partitions. The product loses at most a quadratic exponent in k. -/
theorem solve_deep {ds : List BDD} {xs : List Var}
    (h : Live ds xs) (wide : ∀ v ∈ xs, 2 ≤ (ds.filter (active v)).length)
    {k : Nat} (len : xs.length = 2^k) (room : xs.length < count ds) :
    4^xs.length ≤ 2^((k+2)^2) * (solve ds xs).work := by
  have calls : leftCalls k ≤ (solve ds xs).work :=
    run_deep (tail := []) (by simpa using h) wide len room (Nat.lt_succ_self _)
  rw [len]
  exact Nat.le_trans (leftCalls_bound k) (Nat.mul_le_mul_left _ calls)

#print axioms solve_wide
#print axioms solve_deep
#print axioms solve_work_lower
#print axioms run_two_levels
#print axioms solve_two_levels
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive

private theorem single_eq {ds : List BDD} {xs : List Var}
    (one : connected ds xs = true) :
    Independent.solve ds xs = Independent.single false ds xs := by
  have empty : (xs.filter (fun v => !(Independent.partition ds xs).pick v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mem
    simp [List.all_eq_true.mp one v mem]
  unfold Independent.solve
  cases xs.length with
  | zero => rfl
  | succ k => simp only [Independent.run,empty,List.length_nil,or_true,if_true]

/-- A lower bound on the actual balanced counter of a connected search
that could not certify an answer in the bounded passes. -/
theorem fallback_work {ds : List BDD} {xs : List Var} (size : 4 ≤ xs.length)
    (h : Live ds xs) (sorted : xs.Pairwise Before) (one : connected ds xs = true)
    (miss : ((solve ds xs).stats.complete || (solve ds xs).stats.recovered) = false)
    (high : xs.length < (solve ds xs).cost) :
    let n := xs.length
    2^(n+n/2) ≤ ((n+1) * (n/2+1)) * (solve ds xs).work := by
  have eq : (solve ds xs).toIndependent = Independent.single false ds xs := by
    cases found : (attempt ds xs).answer with
    | none => simpa only [solve,found] using single_eq one
    | some a =>
      have hit := (attempt_sound h sorted).success
      simp only [solve,found,hit,Option.isSome_some] at miss
      contradiction
  change xs.length < (solve ds xs).toIndependent.cost at high
  change _ ≤ _ * (solve ds xs).toIndependent.work
  rw [eq] at high ⊢
  exact Space.solve_work_lower size high

#print axioms fallback_work
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive
