import HandlerSCTPrefix

/-!
Each lookup uses the longest recorded prefix. An insertion can change
several inherited orders. Whenever it does, both orders end in the same
suffix, whose price depends only on the set of tests in the prefix.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

variable {ds : List BDD} {vars xs ys zs : List Var} {t : Table}

theorem lookup_hit (nonempty : xs ≠ []) (hit : t[xs]? = some ys) : lookup t xs = ys := by
  unfold lookup
  cases rev : xs.reverse with
  | nil => exact (nonempty (by simpa using congrArg List.reverse rev)).elim
  | cons v vs =>
    have key : (v :: vs).reverse = xs := by rw [← rev,List.reverse_reverse]
    rw [inheritOrder,key,hit]

theorem lookup_miss (t : Table) (xs : List Var) (v : Var) (miss : (xs ++ [v]) ∉ t) :
    lookup t (xs ++ [v]) = lookup t xs ++ [v] := by
  simp [lookup,inheritOrder,Std.HashMap.getElem?_eq_none miss]

theorem lookup_perm (valid : ∀ ys ∈ t, (lookup t ys).Perm ys) (xs : List Var) :
    (lookup t xs).Perm xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact .rfl
  | cons v vs ih =>
    rw [List.reverse_cons]
    by_cases hit : vs.reverse ++ [v] ∈ t
    · exact valid _ hit
    · rw [lookup_miss _ _ _ hit]
      exact ih.append_right _

private theorem insert_cases (t : Table) (xs ys zs : List Var) :
    lookup (t.insert xs ys) zs = lookup t zs ∨
      ∃ tail, zs = xs ++ tail ∧ lookup (t.insert xs ys) zs = ys ++ tail ∧
        lookup t zs = lookup t xs ++ tail := by
  rw [← List.reverse_reverse zs]
  induction zs.reverse with
  | nil => exact .inl rfl
  | cons v vs ih =>
    rw [List.reverse_cons]
    by_cases eq : xs = vs.reverse ++ [v]
    · subst xs
      refine .inr ⟨[],by simp,?_,by simp⟩
      rw [List.append_nil]
      exact lookup_hit (by simp) (by simp)
    have same : (t.insert xs ys)[vs.reverse ++ [v]]? = t[vs.reverse ++ [v]]? := by
      simp [Std.HashMap.getElem?_insert,eq]
    cases hit : t[vs.reverse ++ [v]]? with
    | some order =>
      exact .inl ((lookup_hit (by simp) (same.trans hit)).trans (lookup_hit (by simp) hit).symm)
    | none =>
      have miss : vs.reverse ++ [v] ∉ t := by simp [Std.HashMap.mem_iff_isSome_getElem?,hit]
      have miss' : vs.reverse ++ [v] ∉ t.insert xs ys := by
        simp [Std.HashMap.mem_iff_isSome_getElem?,same,hit]
      rw [lookup_miss _ _ _ miss',lookup_miss _ _ _ miss]
      rcases ih with he | ⟨tail,key,new,old⟩
      · exact .inl (by rw [he])
      · exact .inr ⟨tail ++ [v],by rw [key,List.append_assoc],
          by rw [new,List.append_assoc],by rw [old,List.append_assoc]⟩

theorem lookup_insert_best (h : Live ds vars) (sub : xs.Sublist vars)
    (best : Best ds xs ys) (ok : (lookup t xs).Perm xs) (old : Best ds zs (lookup t zs)) :
    Best ds zs (lookup (t.insert xs ys) zs) := by
  rcases insert_cases t xs ys zs with same | ⟨tail,key,new,prev⟩
  · rwa [same]
  rw [new,key]
  rw [prev,key] at old
  obtain ⟨rest,full⟩ := sub.exists_perm_append
  have live := h.perm full.symm
  have le : price ds (ys ++ tail) ≤ price ds (lookup t xs ++ tail) := by
    have better := best.2 _ ok
    simp only [price,capped_eq,Space.cost_append,Space.suffix_cost live best.1 tail,
      Space.suffix_cost live ok tail] at better ⊢
    omega
  exact ⟨best.1.append_right _,fun us p => Nat.le_trans le (old.2 us p)⟩

/-- Count the dictionary probes and all variable references in keys
constructed during a lookup, even if no intermediate key is reclaimed. -/
def probeProfile (t : Table) : List Var → List Var × Nat × Nat
  | [] => ([],0,0)
  | v :: vs =>
    match t[(v :: vs).reverse]? with
    | some ys => (ys,1,(v :: vs).length)
    | none =>
      let p := probeProfile t vs
      (p.1 ++ [v],p.2.1 + 1,p.2.2 + (v :: vs).length)

theorem lookup_bounds (t : Table) (xs : List Var) :
    let p := probeProfile t xs.reverse
    p.1 = lookup t xs ∧ p.2.1 ≤ xs.length ∧ p.2.2 ≤ xs.length * xs.length := by
  have aux (ys : List Var) :
      let p := probeProfile t ys
      p.1 = inheritOrder t ys ∧ p.2.1 ≤ ys.length ∧ p.2.2 ≤ ys.length * ys.length := by
    induction ys with
    | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
    | cons v vs ih =>
      obtain ⟨eq,probes,refs⟩ := ih
      cases hit : t[(v :: vs).reverse]? <;>
        simp only [probeProfile,inheritOrder,hit,eq,true_and,List.length_cons,Nat.succ_mul,Nat.mul_succ] <;>
        constructor <;> omega
  simpa only [lookup,List.length_reverse] using aux xs.reverse

#print axioms lookup_bounds
#print axioms lookup_hit
#print axioms lookup_miss
#print axioms lookup_perm
#print axioms lookup_insert_best
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
