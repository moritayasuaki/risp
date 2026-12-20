import HandlerSCTSubsets
import HandlerSCTPowerset

/-!
A segment places only part of the support. Each balanced split is
sound because its second half depends on the set of tests already
placed, regardless of their order in the first half.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

variable {roots ds : List BDD} {vars xs ys zs tail : List Var}

def finish (ds : List BDD) : List Var → List BDD
  | [] => ds
  | v :: vs => finish (problem.step ds v).2 vs

theorem finish_append (ds : List BDD) (xs ys : List Var) :
    finish ds (xs ++ ys) = finish (finish ds xs) ys := by
  induction xs generalizing ds with
  | nil => rfl
  | cons v vs ih => exact ih _

theorem cost_append (ds : List BDD) (xs ys : List Var) :
    problem.cost ds (xs ++ ys) = problem.cost ds xs + problem.cost (finish ds xs) ys := by
  induction xs generalizing ds with
  | nil => simp [Problem.cost,finish]
  | cons v vs ih => simp only [List.cons_append,Problem.cost,finish,ih,Nat.add_assoc]

theorem finish_live (h : Live ds (xs ++ tail)) : Live (finish ds xs) tail := by
  induction xs generalizing ds with
  | nil => exact h
  | cons v vs ih =>
    rw [finish,problem_step]
    exact ih h.step

/-- Every unplaced essential test charges at least one node when
placed, even if the segment does not exhaust the support. -/
theorem segment_lower (h : Live ds (xs ++ tail)) : xs.length ≤ problem.cost ds xs := by
  induction xs generalizing ds with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    obtain ⟨d,hd,dep⟩ := (h.support v).mp List.mem_cons_self
    have on : active v d = true := decide_eq_true ((depends_iff (h.red d hd) v).mp dep)
    have pos : 0 < (ds.filter (active v)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hd,on⟩)
    have rest := ih h.step
    simp only [List.length_cons,Problem.cost,problem_step]
    omega

private theorem reach_tail (h : DP.Reachable roots vars ds xs)
    (p : (ys ++ tail).Perm xs) :
    ∃ us, DP.Reachable roots vars (finish ds ys) us ∧ tail.Perm us := by
  induction ys generalizing ds xs with
  | nil => exact ⟨xs,h,p⟩
  | cons v vs ih =>
    have mem : v ∈ xs := p.subset List.mem_cons_self
    exact ih (h.step mem) (p.trans (List.perm_cons_erase mem)).cons_inv

theorem suffix_cost (h : Live ds (xs ++ tail)) (p : ys.Perm xs) (zs : List Var) :
    problem.cost (finish ds ys) zs = problem.cost (finish ds xs) zs := by
  obtain ⟨us,a,pa⟩ := reach_tail (DP.initial h) (p.append_right tail)
  obtain ⟨vs,b,pb⟩ := reach_tail (ys := xs) (tail := tail) (DP.initial h) .rfl
  have eq := DP.sublist_unique h.once a.sublist b.sublist (pa.symm.trans pb)
  subst vs
  exact a.same_cost b zs

#print axioms suffix_cost
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
