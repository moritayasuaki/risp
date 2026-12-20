import HandlerSCTCount

/-!
A bound on the actual output of the checker for every number of
correlated pairs. Canonicality lets us reason about a small equivalent
circuit instead of replaying the scheduling of every Apply operation.
-/
namespace Risp.HandlerGroup.SizeChange.Correlated
open ROBDD

private theorem paths {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s)
    (g : Graph) : Member s g ↔ g ∈ saturate (base n) := by
  have sound (b : Graph) (hb : Member s b) :=
    generators_subset (base n) (((ROBDD.result ok).2 b).mp hb)
  refine ⟨sound g,fun hg => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (exact_masks n g).mp hg
  obtain ⟨a,ha,sub⟩ := ROBDD.covers_loops ok hg rfl
  obtain ⟨y,hy,rfl⟩ := (exact_masks n a).mp (sound a ha)
  exact incomparable hy hx sub ▸ ha

private theorem bucket {n : Nat} {g : Graph} (hit : g ∈ saturate (base n)) :
    key g = key (graph n 0) := by
  obtain ⟨x,_,rfl⟩ := (exact_masks n g).mp hit
  simp [key,graph]

/-- The solver's roots are determined uniquely by the path language.
This includes every empty bucket, which reduces to the false terminal. -/
theorem canonical_roots {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s)
    (k : Key) :
    s.root k = if k = key (graph n 0) then diagram n else .leaf false := by
  have spec := (ROBDD.result ok).1
  split
  · rename_i eq
    subst k
    apply canonical (spec.reduced _) (reduced n)
    intro f
    apply Bool.eq_iff_iff.mpr
    exact (spec.query _ f).trans (by
      rw [eval_iff]
      constructor
      · rintro ⟨g,hg,_,hit⟩
        exact ⟨g,(paths ok g).mp hg,hit⟩
      · rintro ⟨g,hg,hit⟩
        exact ⟨g,(paths ok g).mpr hg,bucket hg,hit⟩)
  · rename_i miss
    apply canonical (spec.reduced _) (show Reduced (.leaf false) from trivial)
    intro f
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨g,hg,eq,_⟩ := (spec.query k f).mp hit
    exact miss (eq.symm.trans (bucket ((paths ok g).mp hg)))

/-- Compare the executable solvers on the very same input. The bound
counts reachable nonterminal nodes after releasing construction tables. -/
theorem compression (n : Nat) :
    (∃ cs, Symbolic.optimize (base n) = some cs ∧ 2^n ≤ cs.length) ∧
    (∃ s, ROBDD.optimize (base n) = some s ∧ s.nodeCount ≤ 6*n+2 ∧
      ∀ g, Member s g ↔ g ∈ saturate (base n)) := by
  have yes : (ROBDD.optimize (base n)).isSome = true := by
    rw [ROBDD.optimize_eq,safe]
  obtain ⟨s,ok⟩ := Option.isSome_iff_exists.mp yes
  refine ⟨previous n,s,ok,count_bound n s ?_,paths ok⟩
  intro k
  rw [canonical_roots ok k]
  split <;> simp

#print axioms canonical_roots
#print axioms compression
end Risp.HandlerGroup.SizeChange.Correlated
