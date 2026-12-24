import HandlerSCTDivideSound
import HandlerSCTDivideBound
import HandlerSCTDivideTime
import HandlerSCTLimits

/-!
Space is measured on the input DAG, with shared decision nodes and
references to frontier roots. A split streams its midpoint choices.
The current best and the completed first half stay live while the
second half is computed. Failed candidates never feed a larger call.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

variable {roots ds : List BDD} {vars xs l r : List Var} {fuel cap : Nat}

/-- Overapproximate search frames by allowing any midpoint and any
incumbent price at most the current ceiling. The right call takes the
actual left result, and is possible only on a strict improvement. -/
inductive Frame (roots : List BDD) (vars : List Var) : Nat → List BDD → List Var → Nat → Prop
  | start : Frame roots vars (vars.length+1) roots vars (count roots)
  | left {n ds xs limit l r best} (parent : Frame roots vars (n+1) ds xs limit)
      (split : (l ++ r).Perm xs) (short : l.length < xs.length) (le : best ≤ limit) :
      Frame roots vars n ds l (best - r.length)
  | right {n ds xs limit l r best} (parent : Frame roots vars (n+1) ds xs limit)
      (split : (l ++ r).Perm xs) (sl : l.length < xs.length) (sr : r.length < xs.length)
      (le : best ≤ limit) (pass : (run n ds l (best - r.length)).price < best - r.length) :
      Frame roots vars n (run n ds l (best - r.length)).rest r
        (best - (run n ds l (best - r.length)).price)

theorem Frame.affordable (h : Live roots vars) (f : Frame roots vars fuel ds xs cap) :
    xs.length < fuel ∧ (∃ tail, Live ds (xs ++ tail)) ∧
      ∃ prior, ds = finish roots prior ∧ problem.cost roots prior + cap ≤ count roots := by
  induction f with
  | start => exact ⟨Nat.lt_succ_self _,⟨[],by simpa using h⟩,[],rfl,by simp [Problem.cost]⟩
  | @left n ds xs limit l r best parent p short le ih =>
    obtain ⟨len,⟨tail,live⟩,prior,eq,paid⟩ := ih
    have next : Live ds (l ++ (r ++ tail)) := by
      rw [← List.append_assoc]; exact live.perm (p.append_right tail)
    exact ⟨by omega,⟨_,next⟩,prior,eq,by omega⟩
  | @right n ds xs limit l r best parent p sl sr le pass ih =>
    obtain ⟨len,⟨tail,live⟩,prior,eq,paid⟩ := ih
    have mid : Live ds (l ++ (r ++ tail)) := by
      rw [← List.append_assoc]; exact live.perm (p.append_right tail)
    obtain ⟨perm,cost,ends⟩ := (run_correct n (by omega) mid _).1.2 pass
    refine ⟨by omega,⟨tail,?_⟩,prior ++ (run n ds l (best - r.length)).order,?_,?_⟩
    · rw [ends]
      exact finish_live (mid.perm (perm.append_right _))
    · rw [finish_append,← eq,ends]
    · rw [cost_append,← eq,← cost]
      omega

theorem frame_space (h : Live roots vars) (f : Frame roots vars fuel ds xs cap) :
    Small (count roots) ds ∧ ds.length + cap ≤ roots.length + count roots ∧
    count ds ≤ (roots.length + count roots) * count roots ∧
    ∀ v, count (problem.step ds v).2 ≤ 2 * (roots.length + count roots) * count roots := by
  obtain ⟨_,_,prior,rfl,paid⟩ := f.affordable h
  have width := finish_width roots prior
  exact ⟨(small_start h.red).finish _,by omega,(prefix_space h.red prior (by omega)).2⟩

/-- Charge each root reference for a whole input-sized DAG, without
relying on sharing between distinct roots. The final translation maps
are accounted for separately from the search stack. -/
theorem resources (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    let m := count ds
    let width := ds.length + m
    a.work ≤ workBound xs.length ∧
    a.peak ≤ (xs.length+2) * (3 * width) ∧
    a.peak * m ≤ (xs.length+2) * (3 * width) * m ∧
    layerEntries 0 a.order ds ≤ (xs.length+1) * width ∧
    ∀ l r, l ++ r = a.order → (finish ds l).length ≤ width ∧
      count (finish ds l) ≤ width * m := by
  intro a m width
  obtain ⟨perm,price,least⟩ := optimal h sorted
  have le : problem.cost ds a.order ≤ count ds := by
    rw [show problem.cost ds a.order = a.cost from price.symm]
    exact Nat.le_trans (least _ .rfl) (Nat.le_of_eq (baseline h sorted))
  refine ⟨solve_work _ _,solve_peak _ _,Nat.mul_le_mul_right _ (solve_peak _ _),?_,?_⟩
  · apply Nat.le_trans (layer_entries_bound ..)
    rw [show a.order.length = xs.length from perm.length_eq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)
  · intro l r split
    rw [← split,cost_append] at le
    have bound := prefix_space h.red l (by omega)
    exact ⟨bound.1,bound.2.1⟩

#print axioms frame_space
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
