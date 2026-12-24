import HandlerSCTAdaptive
import HandlerSCTWitnessTree

/-!
The root tests x₁ + 2x₂ + ... + 10x₁₀ ≥ 9. Fix x₉ and x₁₀ to false.
A finite Bellman certificate gives a lower bound of 17 on the remaining
eight tests. Projection restores two decisions. A concrete permutation
realizes 19 on the full forest.

The table is evidence for this one example. The optimizer never reads it.
The kernel checks every inequality against actual residual charges.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Weighted

private def subsets : List Var → List (List Var)
  | [] => [[]]
  | v :: xs =>
    let ps := subsets xs
    ps ++ ps.map (v :: ·)

private theorem covered {xs ys : List Var} (h : ys.Sublist xs) : ys ∈ subsets xs := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons _ _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

private def placed (xs rest : List Var) := xs.filter fun v => !rest.contains v

private theorem placed_perm {xs front rest : List Var} (nd : xs.Nodup)
    (p : (front ++ rest).Perm xs) : (placed xs rest).Perm front := by
  obtain ⟨_,_,apart⟩ := List.nodup_append.mp (p.symm.nodup nd)
  have both := p.symm.filter (fun v => !rest.contains v)
  have keep : front.filter (fun v => !rest.contains v) = front := by
    apply List.filter_eq_self.mpr
    intro v mem
    have no : v ∉ rest := fun hv => apart v mem v hv rfl
    simp [no]
  have skipRest : rest.filter (fun v => !rest.contains v) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mem
    simp [mem]
  rw [List.filter_append,keep,skipRest,List.append_nil] at both
  exact both

private def row (t : WitnessTree) (xs : List Var) (price : List Var → Nat)
    (rest : List Var) :=
  let ts := WitnessTree.finish [t] (placed xs rest)
  rest.all fun v => decide (price rest ≤ WitnessTree.fee ts v + price (rest.erase v))

/-- Every path through the subset lattice pays at least the potential
of its start state. Only one representative of each prefix is needed. -/
private theorem suffix {t : WitnessTree} {xs ys : List Var}
    (h : Live [t.bdd] xs) {price : List Var → Nat}
    (empty : price [] = 0) (ok : (subsets xs).all (row t xs price))
    {front rest : List Var} (p : (front ++ rest).Perm xs)
    (sub : rest.Sublist xs) (order : ys.Perm rest) :
    price rest ≤ problem.cost (Space.finish [t.bdd] front) ys := by
  induction ys generalizing front rest with
  | nil =>
    have emp : rest = [] := List.length_eq_zero_iff.mp order.length_eq.symm
    rw [emp,empty]
    exact Nat.zero_le _
  | cons v ys ih =>
    have mem : v ∈ rest := order.subset List.mem_cons_self
    have pass := List.all_eq_true.mp ok rest (covered sub)
    have le := of_decide_eq_true (List.all_eq_true.mp pass v mem)
    have tmp := List.perm_cons_erase mem
    have p' : (front ++ [v] ++ rest.erase v).Perm xs := by
      rw [List.append_assoc]
      exact (tmp.symm.append_left front).trans p
    have later := ih p' (List.erase_sublist.trans sub) (order.trans tmp).cons_inv
    rw [Space.finish_append] at later
    have first :
        problem.cost (Space.finish [t.bdd] front) [v] =
        WitnessTree.fee (WitnessTree.finish [t] (placed xs rest)) v := by
      have eq := placed_perm h.once p
      have live := h.perm ((eq.append_right rest).trans p)
      rw [← Space.suffix_cost (h.perm p) eq]
      have live' : Live ([t].map WitnessTree.bdd) (placed xs rest ++ rest) := live
      change problem.cost (Space.finish ([t].map WitnessTree.bdd) (placed xs rest)) [v] = _
      rw [WitnessTree.finish_eq live']
      have red := (Space.finish_live live').red
      rw [WitnessTree.finish_eq live'] at red
      rw [Problem.cost,WitnessTree.step red,Problem.cost]
      rfl
    change price rest ≤ problem.cost _ ([v] ++ ys)
    rw [Space.cost_append,first]
    exact Nat.le_trans le (Nat.add_le_add_left later _)

/-- Zero-based index i has weight i+1. -/
def ramp (k : Nat) : List Nat → BDD
  | [] => .leaf (k == 0)
  | i :: is => if k == 0 then .leaf true else
      mk (i,none) (ramp k is) (ramp (k-(i+1)) is)

def forest := [ramp 9 (List.range 10)]
def tests : List Var := (List.range 10).map (fun i => (i,none))

def total (f : Var → Bool) (is : List Nat) :=
  (is.map (fun i => if f (i,none) then i+1 else 0)).sum

theorem threshold (k : Nat) (is : List Nat) (f : Var → Bool) :
    eval (ramp k is) f = true ↔ k ≤ total f is := by
  induction is generalizing k with
  | nil => simp [ramp,eval,total]
  | cons i is ih =>
    rw [ramp]
    split
    · rename_i k0
      simp [beq_iff_eq.mp k0,eval]
    · rw [eval_mk]
      cases val : f (i,none) <;> simp [ih,total,val] <;> omega

private def reflectedRamp (k : Nat) : List Nat → WitnessTree
  | [] => .leaf (k == 0)
  | i :: is => if k == 0 then .leaf true else
      WitnessTree.make (i,none) (reflectedRamp k is) (reflectedRamp (k-(i+1)) is)

private theorem reflected (k : Nat) (is : List Nat) :
    ramp k is = (reflectedRamp k is).bdd := by
  induction is generalizing k with
  | nil => rfl
  | cons i is ih =>
    rw [ramp,reflectedRamp]
    split
    · rfl
    · rw [WitnessTree.build,ih,ih]

private def root := reflectedRamp 9 (List.range 10)
private def core := reflectedRamp 9 (List.range 8)
private def kept : List Var := (List.range 8).map (fun i => (i,none))
private def dropTests : List Var := [(8,none),(9,none)]

set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

private theorem live : Live [root.bdd] tests :=
  WitnessTree.live (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem coreLive : Live [core.bdd] kept :=
  WitnessTree.live (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem agree : forest = [root.bdd] := by rw [forest,reflected]; rfl

/-- Each mask bit marks a remaining test. Rows follow increasing mask
order. The proof only needs a lower bound per row. -/
private def prices : List Nat :=
  [
     0, 1, 1, 3, 1, 3, 3, 6, 1, 2, 3, 5, 3, 5, 6, 9,
     1, 3, 3, 6, 3, 5, 6, 9, 3, 5, 6, 9, 6, 8, 9,12,
     1, 3, 3, 5, 3, 6, 6, 9, 3, 5, 6, 8, 7,10,11,12,
     3, 6, 6, 9, 7,10,10,12, 6, 9,10,12,11,12,12,14,
     1, 2, 3, 5, 3, 5, 6, 9, 3, 4, 6, 8, 6, 8, 9,12,
     3, 5, 6, 9, 7, 9,11,13, 6, 8,10,12,10,12,13,15,
     3, 5, 6, 8, 6, 9,10,12, 6, 8,10,11,10,13,14,14,
     6, 9,10,13,11,13,14,15,10,13,15,14,15,15,15,16,
     1, 3, 3, 6, 3, 6, 6, 9, 3, 5, 6, 9, 6, 9,10,13,
     3, 6, 6, 9, 6, 8, 9,11, 6, 9,10,13,10,12,13,14,
     3, 6, 6, 8, 6, 9,10,12, 6, 9,10,12,11,13,15,15,
     6, 9,10,12,10,12,13,14,10,13,15,15,15,15,15,16,
     3, 5, 6, 9, 6, 9,10,13, 6, 8,10,12,10,13,14,15,
     6, 9,10,13,10,12,14,14,10,13,15,15,14,16,17,16,
     6, 9, 9,11,10,13,13,14,10,13,14,15,15,17,17,16,
    10,13,14,15,15,16,16,16,15,17,18,16,18,17,17,17
  ]

private def price (vs : List Var) :=
  prices[(vs.map (fun v => 2^v.1)).sum]?.getD 0

private theorem verified : (subsets kept).all (row core kept price) = true := by
  decide +kernel

private theorem coreLower {ys : List Var} (p : ys.Perm kept) :
    17 ≤ problem.cost [core.bdd] ys := by
  have bound := suffix coreLive (price := price) (by decide +kernel) verified
    (front := []) (rest := kept) .rfl (List.Sublist.refl _) p
  rw [show price kept = 17 by decide +kernel] at bound
  exact bound

/-- Even interleaving either of the two heaviest tests cannot save a
decision. Fix both to false, then charge for the two omitted tests. -/
theorem lower {ys : List Var} (p : ys.Perm tests) : 19 ≤ problem.cost forest ys := by
  have projected : Projection.project [root.bdd] dropTests false = [core.bdd] := by
    rw [WitnessTree.project _ (live.red _ List.mem_cons_self),
      show WitnessTree.restrict dropTests root = core by decide +kernel]
  have sp := WitnessTree.support_eq coreLive (by decide +kernel)
  have le := Projection.lower live dropTests false ys p
  have perm := Projection.perm live dropTests false ys p
  dsimp only at le perm
  rw [projected,sp] at le perm
  have bound := coreLower perm
  rw [agree]
  rw [show tests.length = 10 from rfl,show kept.length = 8 from rfl] at le
  omega

/-- The witness in one-based notation is x₄,x₅,x₃,x₁,x₂,x₆,x₇,x₈,x₉,x₁₀. -/
def order : List Var := [3,4,2,0,1,5,6,7,8,9].map (fun i => (i,none))

/-- This ten-test order attains the lower bound. -/
theorem witness : order.Perm tests ∧ problem.cost forest order = 19 := by
  have p : order.Perm tests := List.isPerm_iff.mp (by decide +kernel)
  refine ⟨p,?_⟩
  rw [agree]
  change problem.cost ([root].map WitnessTree.bdd) order = _
  rw [WitnessTree.cost_eq (ts := [root]) (live.perm p)]
  decide +kernel

theorem optimized :
    let a := Adaptive.solve forest tests
    a.order.Perm tests ∧ a.cost = 19 ∧ problem.cost forest a.order = 19 := by
  have h : Live forest tests := agree.symm ▸ live
  obtain ⟨p,cost,best⟩ := Adaptive.optimal h (by decide +kernel)
  have le := best order witness.1
  rw [witness.2] at le
  have ge := lower p
  rw [← cost] at ge
  exact ⟨p,Nat.le_antisymm le ge,cost.symm.trans (Nat.le_antisymm le ge)⟩

#print axioms threshold
#print axioms lower
#print axioms witness
#print axioms optimized
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Weighted
