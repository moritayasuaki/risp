import HandlerSCTBarrierChain
import HandlerSCTWitnessTree

/-!
A root lookup can determine which order is optimal while revealing
no new decision nodes. The singleton u and the three pairwise
conjunctions on u,x,y are fixed. Adding the root x forces y before x
for optimal sharing, whereas adding y forces x before y.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe

open Barrier (atom chain)

private def u : Var := (0,none)
private def x : Var := (1,none)
private def y : Var := (2,none)

def gate : List Var := [u,x,y]

def fixed : List BDD :=
  [atom u,chain true [u,x],chain true [u,y],chain true [x,y]]

def bit (b : Bool) := if b then atom y else atom x

theorem gate_sorted : gate.Pairwise Before := by decide

theorem fixed_length : fixed.length = 4 := rfl

theorem below (v : Var) (mem : v ∈ gate) : v.1 < 3 := by
  simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> decide

/-- Both choices are already children of fixed roots. -/
theorem present (b : Bool) : ∃ d ∈ fixed, Reach d (bit b) := by
  cases b
  · refine ⟨chain true [u,x],by simp [fixed],?_⟩
    simp [Barrier.chain_true,bit,atom,Reach]
  · refine ⟨chain true [u,y],by simp [fixed],?_⟩
    simp [Barrier.chain_true,bit,atom,Reach]

theorem fixed_live : Live fixed gate := by
  have ux : [u,x].Pairwise Before := by decide
  have uy : [u,y].Pairwise Before := by decide
  have xy : [x,y].Pairwise Before := by decide
  refine ⟨?_,?_,by decide,?_⟩
  · simp [fixed,atom,Barrier.chain_true,chain.eq_1,u,x,y]
  · intro d mem
    simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact Barrier.chain_reduced _ (by simp)
    · exact Barrier.chain_reduced _ ux
    · exact Barrier.chain_reduced _ uy
    · exact Barrier.chain_reduced _ xy
  · intro v
    simp [fixed,gate,Barrier.atom_dep,Barrier.chain_dep true ux,Barrier.chain_dep true uy,
      Barrier.chain_dep true xy]
    grind

theorem gate_live (b : Bool) : Live (fixed ++ [bit b]) gate := by
  refine ⟨?_,?_,fixed_live.once,?_⟩
  · cases b <;> simp [fixed,atom,bit,Barrier.chain_true,chain.eq_1,u,x,y]
  · intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · exact fixed_live.red _ mem
    · obtain rfl := List.mem_singleton.mp mem
      cases b <;> exact Barrier.chain_reduced _ (by simp)
  · intro v
    constructor
    · intro mem
      obtain ⟨d,hd,dep⟩ := (fixed_live.support v).mp mem
      exact ⟨d,List.mem_append_left _ hd,dep⟩
    · rintro ⟨d,hd,dep⟩
      rcases List.mem_append.mp hd with mem|mem
      · exact (fixed_live.support v).mpr ⟨d,mem,dep⟩
      · obtain rfl := List.mem_singleton.mp mem
        cases b <;> simp [bit,Barrier.atom_dep] at dep <;> simp [gate,dep]

theorem touch {d : BDD} (b : Bool) (mem : d ∈ fixed ++ [bit b]) : ∃ v, Depends d v := by
  have node : (Matching.label d).isSome := by
    cases b <;> simp [fixed,bit] at mem <;>
      rcases mem with rfl|rfl|rfl|rfl|rfl <;>
      simp [atom,Barrier.chain_true,Matching.label]
  obtain ⟨_,v,_,on,_⟩ := Matching.paid_root (gate_live b) mem node
  exact ⟨v,(depends_iff ((gate_live b).red d mem) v).mpr (of_decide_eq_true on)⟩

private def single (v : Var) : WitnessTree := .node v (.leaf false) (.leaf true)

private def pair (a b : Var) : WitnessTree := .node a (.leaf false) (single b)

private def trees (b : Bool) :=
  [single u,pair u x,pair u y,pair x y,if b then single y else single x]

private theorem price (b : Bool) {ys : List Var} (p : ys.Perm gate) :
    problem.cost (fixed ++ [bit b]) ys = WitnessTree.cost (trees b) ys := by
  have eq : fixed ++ [bit b] = (trees b).map WitnessTree.bdd := by
    cases b <;> simp [fixed,bit,atom,Barrier.chain_true,chain.eq_1,trees,pair,single,WitnessTree.bdd]
  rw [eq]
  apply WitnessTree.cost_eq
  rw [← eq]
  exact (gate_live b).perm p

private theorem orders {ys : List Var} (p : ys.Perm gate) :
    ys = [u,x,y] ∨ ys = [u,y,x] ∨ ys = [x,u,y] ∨ ys = [x,y,u] ∨
    ys = [y,u,x] ∨ ys = [y,x,u] := by
  have len : ys.length = 3 := p.length_eq
  match ys with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  | [a,b,c] =>
    have nd := p.symm.nodup fixed_live.once
    have ha : a ∈ gate := p.subset (by simp)
    have hb : b ∈ gate := p.subset (by simp)
    have hc : c ∈ gate := p.subset (by simp)
    simp [gate] at ha hb hc nd
    grind

/-- No single order is optimal for both choices of the hidden root.
Kernel computation on the six orders uses the verified shared price. -/
theorem incompatible {ys : List Var} (p : ys.Perm gate)
    (opt : ∀ b zs, List.Perm zs gate →
      problem.cost (fixed ++ [bit b]) ys ≤ problem.cost (fixed ++ [bit b]) zs) : False := by
  have py : [y,x,u].Perm gate := by decide
  have px : [x,y,u].Perm gate := by decide
  have a := opt false _ py
  have b := opt true _ px
  rw [price false p,price false py] at a
  rw [price true p,price true px] at b
  have impossible : ¬ (WitnessTree.cost (trees false) ys ≤ WitnessTree.cost (trees false) [y,x,u] ∧
    WitnessTree.cost (trees true) ys ≤ WitnessTree.cost (trees true) [x,y,u]) := by
    rcases orders p with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact impossible ⟨a,b⟩

#print axioms gate_sorted
#print axioms fixed_length
#print axioms below
#print axioms touch
#print axioms present
#print axioms fixed_live
#print axioms gate_live
#print axioms incompatible
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe
