import HandlerSCTAntichain

/-!
Minimize the recurring calls before building the decision diagrams.
Subsumption respects both endpoint compatibility and composition,
so pointwise image and union can compute the exact closure of these
generators while preserving the verdict for the entire program.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

def generators (base : List Graph) := (reduce [] (cyclic base)).reverse

private theorem subset_cyclic (base : List Graph) :
    saturate (generators base) ⊆ saturate (cyclic base) := by
  have sub : reduce [] (cyclic base) ⊆ cyclic base := by simpa using reduce_subset [] (cyclic base)
  intro g hg
  exact saturate_induction (base := generators base)
    (P := fun a => a ∈ saturate (cyclic base))
    (fun _ h => mem_saturate (sub (List.mem_reverse.mp h)))
    (fun _ _ ha hb ends => saturate_closed _ ha hb ends) g hg

theorem generators_subset (base : List Graph) : saturate (generators base) ⊆ saturate base :=
  (subset_cyclic base).trans (pruned_subset base)

theorem generators_cover (base : List Graph) :
    Covers (saturate (generators base)) (saturate (cyclic base)) := by
  apply saturate_induction (P := Dominates (saturate (generators base)))
  · intro a ha
    obtain ⟨g,hg,ga⟩ := reduce_covers [] (cyclic base) a (List.mem_append_right _ ha)
    exact ⟨g,mem_saturate (List.mem_reverse.mpr hg),ga⟩
  · rintro a b ⟨g,hg,ga⟩ ⟨h,hh,hb⟩ ends
    have linked := ga.dst.trans (ends.trans hb.src.symm)
    exact ⟨compose g h,saturate_closed _ hg hh linked,ga.compose hb⟩

/-- The minima of the symbolic closure are needed only in the proof.
A discarded failing cycle forces a failing minimal representative
by the antichain square argument. -/
theorem generators_eq (base : List Graph) :
    (saturate (generators base)).all passes = (saturate base).all passes := by
  rw [← prune_eq base]
  let paths := saturate (generators base)
  have sub : reduce [] paths ⊆ paths := by simpa using reduce_subset [] paths
  have cover : Covers (reduce [] paths) paths := by simpa using reduce_covers [] paths
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro pass
    exact Anti.passes_of_cover (reduce_antichain empty_antichain paths)
      (sub.trans (subset_cyclic base)) (cover.trans (generators_cover base))
      (List.all_eq_true.mpr fun g hg => List.all_eq_true.mp pass g (sub hg))
  · intro pass
    exact List.all_eq_true.mpr fun g hg => List.all_eq_true.mp pass g (subset_cyclic base hg)

#print axioms generators_eq
#print axioms generators_subset
#print axioms generators_cover
end Risp.HandlerGroup.SizeChange.ROBDD
