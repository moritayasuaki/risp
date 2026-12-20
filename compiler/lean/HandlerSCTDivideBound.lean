import HandlerSCTDivide

/-!
Root storage during balanced ordering. A subcall inherits a width
and a price ceiling whose sum never increases. The parent retains
at most three such frontiers while a child is active.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

private def Bounded (fuel width limit : Nat) (a : Report) : Prop :=
  a.price ≤ limit ∧ a.rest.length ≤ width + a.price ∧
    a.peak ≤ (fuel+1) * (3 * (width + limit))

private theorem stopped (fuel width limit : Nat) :
    Bounded fuel width limit (stop limit width) := by
  simp only [Bounded,stop,List.length_nil,Nat.succ_mul]
  omega

private theorem inherit_peak {n width limit child cap : Nat} {a : Report}
    (ok : Bounded n child cap a) (le : child + cap ≤ width + limit) :
    a.peak ≤ (n + 1) * (3 * (width + limit)) :=
  Nat.le_trans ok.2.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))

private theorem trial_bound {n : Nat}
    (ih : ∀ ds xs limit, Bounded n ds.length limit (run n ds xs limit))
    (ds : List BDD) (limit : Nat) (l r : List Var) (old : Report)
    (ho : Bounded (n+1) ds.length limit old) :
    Bounded (n+1) ds.length limit (trial (run n) ds l r old) := by
  unfold trial
  split
  · exact ho
  let x := run n ds l (old.price - r.length)
  have hx : Bounded n ds.length (old.price - r.length) x := ih _ _ _
  obtain ⟨price,width,prior⟩ := ho
  have left := inherit_peak (width := ds.length) (limit := limit) hx (by omega)
  have xwidth := hx.2.1
  have xprice := hx.1
  have held : ds.length + old.rest.length + x.rest.length ≤ 3 * (ds.length + limit) := by
    omega
  have first : max old.peak (ds.length + old.rest.length + x.peak) ≤
      (n+1+1) * (3 * (ds.length + limit)) := by
    apply Nat.max_le.mpr
    refine ⟨prior,?_⟩
    rw [Nat.succ_mul]
    omega
  dsimp only
  split
  · exact ⟨price,width,first⟩
  let y := run n x.rest r (old.price - x.price)
  have hy : Bounded n x.rest.length (old.price - x.price) y := ih _ _ _
  have right := inherit_peak (width := ds.length) (limit := limit) hy (by omega)
  have both : max (max old.peak (ds.length + old.rest.length + x.peak))
      (ds.length + old.rest.length + x.rest.length + y.peak) ≤
      (n+1+1) * (3 * (ds.length + limit)) := by
    apply Nat.max_le.mpr
    refine ⟨first,?_⟩
    rw [Nat.succ_mul]
    omega
  have ywidth := hy.2.1
  have yprice := hy.1
  split
  · refine ⟨?_,?_,both⟩
    · change x.price + y.price ≤ limit
      omega
    · change y.rest.length ≤ ds.length + (x.price + y.price)
      omega
  · exact ⟨price,width,both⟩

private theorem bounded (fuel : Nat) (ds : List BDD) (xs : List Var) (limit : Nat) :
    Bounded fuel ds.length limit (run fuel ds xs limit) := by
  induction fuel generalizing ds xs limit with
  | zero => exact stopped _ _ _
  | succ n ih =>
    rw [run]
    dsimp only
    split
    · exact stopped _ _ _
    cases xs with
    | nil =>
      simp only [Bounded,Nat.succ_mul]
      omega
    | cons v vs =>
      cases vs with
      | nil =>
        dsimp only
        split
        · rename_i cheap
          refine ⟨Nat.le_of_lt cheap,step_width ds v,?_⟩
          have := step_width ds v
          simp only [Nat.succ_mul]
          omega
        · exact stopped _ _ _
      | cons w ws =>
        simp only [halves_eq]
        exact splits_invariant _ _ _ _ _ (stopped _ _ _)
          (fun l r _ _ old => trial_bound ih ds limit l r old)

/-- Peak live references to residual roots, including parent frames.
This bound needs no assumption about the Boolean functions themselves. -/
theorem run_peak (fuel : Nat) (ds : List BDD) (xs : List Var) (limit : Nat) :
    let a := run fuel ds xs limit
    a.price ≤ limit ∧ a.rest.length ≤ ds.length + a.price ∧
      a.peak ≤ (fuel+1) * (3 * (ds.length + limit)) :=
  bounded fuel ds xs limit

theorem solve_peak (ds : List BDD) (xs : List Var) :
    (solve ds xs).peak ≤ (xs.length+2) * (3 * (ds.length + count ds)) :=
  (run_peak (xs.length+1) ds xs (count ds)).2.2

#print axioms run_peak
#print axioms solve_peak
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
