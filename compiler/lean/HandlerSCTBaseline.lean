import HandlerSCTResidual

/-!
At the first remaining variable in the original order, the active
functions are exactly the roots testing that variable. Their cofactors
are already present as children. This identifies the initial incumbent
with the shared node count before packing.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

private theorem root_mem {ds xs w l r stamp} (h : Live ds xs)
    (mem : BDD.node w l r stamp ∈ ds) : w ∈ xs :=
  (h.support w).mpr ⟨_,mem,(depends_node (h.red _ mem) w).mpr (.inl rfl)⟩

private theorem at_head {v : Var} {d : BDD} (rd : Reduced d)
    (first : After v d ∨ hasRoot v d = true) :
    active v d = hasRoot v d ∧ fork v d = children v d := by
  rcases first with later | same
  · have off : active v d = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      obtain ⟨f,ne⟩ := (depends_iff rd v).mpr (of_decide_eq_true on)
      exact ne (by rw [eval_after rd later,eval_after rd later])
    cases d with
    | leaf => simp [fork,off,hasRoot,children]
    | node w l r stamp =>
      have ne : v ≠ w := by
        rintro rfl
        exact Before.asymm later later
      simp [fork,off,hasRoot,children,ne]
  · cases d with
    | leaf => contradiction
    | node w l r stamp =>
      have eq : v = w := of_decide_eq_true same
      subst w
      have lo : cofactor v false (.node v l r stamp) = l := by
        apply canonical (cofactor_reduced _ _ rd) rd.2.2.2.2.1
        intro f
        rw [cofactor_eval _ _ rd,pick rd]
        rfl
      have hi : cofactor v true (.node v l r stamp) = r := by
        apply canonical (cofactor_reduced _ _ rd) rd.2.2.2.2.2
        intro f
        rw [cofactor_eval _ _ rd,pick rd]
        rfl
      simp [fork,active,lo,hi,rd.2.1,children,hasRoot]

theorem baseline {ds xs} (h : Live ds xs) (sorted : xs.Pairwise Before) :
    problem.cost ds xs = count ds := by
  induction xs generalizing ds with
  | nil =>
    apply Eq.symm
    apply count_leaves
    intro d hd
    cases d with
    | leaf b => exact ⟨b,rfl⟩
    | node => exact False.elim (List.not_mem_nil (root_mem h hd))
  | cons v xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have ready : ∀ d ∈ ds, Reduced d ∧ (After v d ∨ hasRoot v d = true) := by
      intro d hd
      refine ⟨h.red d hd,?_⟩
      cases d with
      | leaf => exact .inl trivial
      | node w l r stamp =>
        obtain rfl | later := List.mem_cons.mp (root_mem h hd)
        · exact .inr (decide_eq_true rfl)
        · exact .inl (first _ later)
    have split := fun d hd => at_head (ready d hd).1 (ready d hd).2
    have next : count (advance ds v) = count (ds.flatMap (children v)) := by
      apply count_congr
      intro z
      rw [advance,List.mem_eraseDups,List.mem_flatMap,List.mem_flatMap]
      exact exists_congr fun d => and_congr_right fun hd => by rw [(split d hd).2]
    simp only [Problem.cost,problem_step]
    rw [ih h.step rest,next,count_step v ds h.nd ready,
      List.filter_congr (fun d hd => (split d hd).1)]

#print axioms baseline
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
