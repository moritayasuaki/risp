import HandlerSCTAdaptive
import HandlerSCTWitnessTree

/-!
Concrete optimum for a disjunction of three majorities and three
single tests. Each projected triple needs one extra decision.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Majority

private def disj (is : List Nat) : WitnessTree :=
  is.foldr (fun i lo => .node (i,none) lo (.leaf true)) (.leaf false)

private def group (i : Nat) (f : WitnessTree) : WitnessTree :=
  let z := WitnessTree.node (i+2,none) f (.leaf true)
  .node (i,none) (.node (i+1,none) f z) (.node (i+1,none) z (.leaf true))

private def root := group 0 (group 3 (group 6 (disj [9,10,11])))

private def either (xs : List Nat) : BDD :=
  xs.foldr (fun i lo => mk (i,none) lo (.leaf true)) (.leaf false)

private def majorityOr (i : Nat) (tail : BDD) : BDD :=
  let z := mk (i+2,none) tail (.leaf true)
  mk (i,none) (mk (i+1,none) tail z) (mk (i+1,none) z (.leaf true))

/-- A single root. Take the OR of three majorities on successive
triples, and the remaining three individual tests. -/
def forest : List BDD :=
  [majorityOr 0 (majorityOr 3 (majorityOr 6 (either [9,10,11])))]

def tests : List Var := (List.range 12).map (fun i => (i,none))

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem example_live : Live [root.bdd] tests :=
  WitnessTree.live (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reflected : forest = [root.bdd] := by
  change [root.compile] = _
  rw [WitnessTree.compile_eq (example_live.red root.bdd List.mem_cons_self)]

/-- The input order witnesses an upper bound of fifteen. -/
theorem witness : problem.cost forest tests = 15 := by
  rw [reflected,baseline example_live (by decide +kernel)]
  exact (WitnessTree.price root).trans (by decide +kernel)

private def triple (i : Nat) : List Var := [(i,none),(i+1,none),(i+2,none)]

private def bonus (ys : List Var) (g : List Var × Bool) :=
  let es := Additive.project [root.bdd] tests g.1 g.2
  problem.cost es (ys.filter (support es).contains) - (support es).length

private def check (i : Nat) :=
  let t := group i (.leaf false)
  root.restrict (tests.filter fun v => !(triple i).contains v) == t &&
    t.valid && t.uses (triple i) && decide (triple i).Nodup &&
    decide ((triple i).Pairwise Before) && WitnessTree.sym (triple i) t &&
    t.all.eraseDups.length == 4

/-- Fix all outside tests to false. Each projected majority costs four
in every order by symmetry, contributing one extra decision. -/
private theorem price_three {ys : List Var} (p : ys.Perm tests) (i : Nat)
    (h : check i) : bonus ys (triple i,false) = 1 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨proj,ok⟩,vs⟩,nd⟩,sorted⟩,sym⟩,sz⟩ := h
  let t := group i (.leaf false)
  have live := WitnessTree.live ok vs nd
  have projected : Additive.project [root.bdd] tests (triple i) false = [t.bdd] := by
    unfold Additive.project
    rw [WitnessTree.project _ (example_live.red root.bdd List.mem_cons_self),proj]
  have perm := Additive.perm example_live p (triple i) false
  have sp : support [t.bdd] = triple i := WitnessTree.support_eq live sorted
  dsimp only [bonus]
  dsimp only at perm
  rw [projected,sp] at perm ⊢
  rw [Symmetry.price live sorted (WitnessTree.symmetric (WitnessTree.reduced ok) sym) perm,
    WitnessTree.price,sz]
  rfl

private def groups : List (List Var × Bool) :=
  [(triple 0,false),(triple 3,false),(triple 6,false)]

/-- All permutations are covered, even when the three triples interleave. -/
theorem lower {ys : List Var} (p : ys.Perm tests) : 15 ≤ problem.cost forest ys := by
  rw [reflected]
  have le := Additive.lower example_live p groups (by decide +kernel)
  change tests.length + (groups.map (bonus ys)).sum ≤ _ at le
  have first := price_three p 0 (by decide +kernel)
  have second := price_three p 3 (by decide +kernel)
  have third := price_three p 6 (by decide +kernel)
  simp only [groups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,first,second,third] at le
  exact le

/-- Instantiate the production optimizer's correctness theorem on
the concrete forest, independently of which certificate it chooses. -/
theorem optimized :
    let a := Adaptive.solve forest tests
    a.order.Perm tests ∧ a.cost = 15 ∧ problem.cost forest a.order = 15 := by
  have live : Live forest tests := reflected.symm ▸ example_live
  obtain ⟨p,cost,best⟩ := Adaptive.optimal live (by decide +kernel)
  have le := best tests (.refl _)
  rw [witness] at le
  have ge := lower p
  rw [← cost] at ge
  exact ⟨p,Nat.le_antisymm le ge,cost.symm.trans (Nat.le_antisymm le ge)⟩

#print axioms optimized
#print axioms witness
#print axioms lower
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Majority
