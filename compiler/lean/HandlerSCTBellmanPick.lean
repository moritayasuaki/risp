import HandlerSCTFrontierBound
import HandlerSCTPrefix

/-!
A rolling prefix layer stores only exceptions to the input order.
A representative needs to dominate only prefixes that can appear
in a complete order strictly improving the incumbent. Appending the
last test preserves this conditional guarantee because every ordering
of the earlier tests leaves the same price for the appended test.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman

def read (t : Sparse.Table) (ys : List Var) := t[ys]?.getD ys

structure Good (ds : List BDD) (xs : List Var) (cap k : Nat) (t : Sparse.Table) : Prop where
  perm : ∀ ys : List Var, ys.Sublist xs → ys.length = k → (read t ys).Perm ys
  le : ∀ ys : List Var, ys.Sublist xs → ys.length = k → ∀ u tail : List Var,
    u.Perm ys → (u ++ tail).Perm xs → problem.cost ds (u ++ tail) < cap →
    Sparse.price ds (read t ys) ≤ Sparse.price ds u

private def candidate (t : Sparse.Table) (ys : List Var) (v : Var) :=
  read t (ys.erase v) ++ [v]

/-- Keep the incumbent price alongside the order. Each last test
requires one lookup and one capped evaluation. Ties retain the
original order when it attains the minimum. -/
private def visit (ds : List BDD) (t : Sparse.Table) (ys : List Var)
    (a : List Var × Nat) (v : Var) :=
  let next := candidate t ys v
  let price := Sparse.price ds next
  if price < a.2 then (next,price) else a

def pick (ds : List BDD) (t : Sparse.Table) (ys : List Var) : List Var :=
  (ys.foldl (visit ds t ys) (ys,Sparse.price ds ys)).1

theorem initial (ds : List BDD) (xs : List Var) (cap : Nat) : Good ds xs cap 0 ∅ := by
  constructor
  · intro ys _ _
    simp [read]
  · intro ys _ len u tail p _ _
    have nil := List.length_eq_zero_iff.mp len
    subst ys
    have empty := List.perm_nil.mp p
    simp [read,empty]

variable {ds : List BDD} {xs ys : List Var} {cap k : Nat} {t : Sparse.Table}

private theorem scan (vs : List Var) (valid : ∀ v ∈ vs, (candidate t ys v).Perm ys)
    (a : List Var × Nat) (p : a.1.Perm ys) (eq : a.2 = Sparse.price ds a.1) :
    let best := (vs.foldl (visit ds t ys) a).1
    best.Perm ys ∧ Sparse.price ds best ≤ a.2 ∧
      ∀ v ∈ vs, Sparse.price ds best ≤ Sparse.price ds (candidate t ys v) := by
  induction vs generalizing a with
  | nil => exact ⟨p,Nat.le_of_eq eq.symm,by simp⟩
  | cons v vs ih =>
    have rest := ih (fun w hw => valid w (List.mem_cons_of_mem _ hw))
    simp only [List.foldl_cons,visit]
    split
    · rename_i lt
      obtain ⟨perm,le,all⟩ := rest (candidate t ys v,Sparse.price ds (candidate t ys v))
        (valid _ List.mem_cons_self) rfl
      exact ⟨perm,Nat.le_trans le (Nat.le_of_lt lt),fun w hw =>
        (List.mem_cons.mp hw).elim (fun e => e.symm ▸ le) (all w)⟩
    · rename_i ge
      obtain ⟨perm,le,all⟩ := rest a p eq
      refine ⟨perm,le,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | mem
      · exact Nat.le_trans le (Nat.le_of_not_gt ge)
      · exact all w mem

theorem pick_spec (h : Live ds xs) (g : Good ds xs cap k t)
    (sub : ys.Sublist xs) (len : ys.length = k+1) :
    (pick ds t ys).Perm ys ∧ ∀ u tail : List Var, u.Perm ys → (u ++ tail).Perm xs →
      problem.cost ds (u ++ tail) < cap → Sparse.price ds (pick ds t ys) ≤ Sparse.price ds u := by
  have shorter (v : Var) (mem : v ∈ ys) : (ys.erase v).length = k := by
    rw [List.length_erase_of_mem mem,len]
    rfl
  have valid : ∀ v ∈ ys, (candidate t ys v).Perm ys := by
    intro v mem
    have prior := g.perm _ (List.erase_sublist.trans sub) (shorter v mem)
    exact (prior.append_right [v]).trans
      (List.perm_append_comm.trans (List.perm_cons_erase mem).symm)
  obtain ⟨perm,_,best⟩ := scan ys valid (ys,Sparse.price ds ys) .rfl rfl
  refine ⟨perm,?_⟩
  intro u tail p full cheap
  cases rev : u.reverse with
  | nil =>
    have eq := congrArg List.length rev
    rw [List.length_reverse,p.length_eq,len] at eq
    contradiction
  | cons v vs =>
    have eq : u = vs.reverse ++ [v] := by simpa using congrArg List.reverse rev
    subst u
    have front : (v :: vs.reverse).Perm ys :=
      (List.perm_append_comm (l₁ := [v]) (l₂ := vs.reverse)).trans p
    have mem := front.subset List.mem_cons_self
    have prior := (front.trans (List.perm_cons_erase mem)).cons_inv
    have saved := g.perm _ (List.erase_sublist.trans sub) (shorter v mem)
    rw [List.append_assoc] at full cheap
    have le := g.le _ (List.erase_sublist.trans sub) (shorter v mem) _ _ prior full cheap
    refine Nat.le_trans (best v mem) ?_
    have same := Space.suffix_cost (h.perm full) (saved.trans prior.symm) [v]
    simp only [candidate,Sparse.price,Sparse.capped_eq,Space.cost_append,same] at le ⊢
    omega

#print axioms initial
#print axioms pick_spec

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman
