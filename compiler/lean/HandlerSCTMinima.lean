import HandlerSCTSubsumption

/-!
Insert each new graph into the current minimal set. A covered graph is
discarded immediately. A new minimum replaces the stronger graphs that
it covers. No comparison between two old graphs is needed.
-/
namespace Risp.HandlerGroup.SizeChange

def Dominates (xs : List Graph) (g : Graph) : Prop := ∃ h ∈ xs, Sub h g

instance (xs : List Graph) (g : Graph) : Decidable (Dominates xs g) :=
  decidable_of_iff ((xs.any fun h => decide (Sub h g)) = true) (by simp [Dominates])

def Covers (xs ys : List Graph) : Prop := ∀ g ∈ ys, Dominates xs g

structure Antichain (xs : List Graph) : Prop where
  nodup : xs.Nodup
  eq : ∀ {a b}, a ∈ xs → b ∈ xs → Sub a b → a = b

variable {xs ys zs : List Graph} {a b : Graph}

theorem Dominates.of_mem (ha : a ∈ xs) : Dominates xs a :=
  ⟨a, ha, Sub.refl a⟩

theorem Dominates.trans (h : Dominates xs a) (ab : Sub a b) : Dominates xs b := by
  obtain ⟨g,hg,ga⟩ := h
  exact ⟨g,hg,ga.trans ab⟩

theorem Covers.refl (xs : List Graph) : Covers xs xs :=
  fun _ ha => .of_mem ha

theorem Covers.trans (h : Covers xs ys) (k : Covers ys zs) : Covers xs zs := by
  intro g hg
  obtain ⟨b,hb,bg⟩ := k g hg
  exact (h b hb).trans bg

theorem empty_antichain : Antichain [] := ⟨.nil, by simp⟩

private def offer (xs : List Graph) (g : Graph) : List Graph :=
  if Dominates xs g then xs else g :: xs.filter (fun h => decide (¬ Sub g h))

private theorem offer_antichain (h : Antichain xs) (g : Graph) :
    Antichain (offer xs g) := by
  unfold offer
  split
  · exact h
  · rename_i fresh
    constructor
    · apply List.nodup_cons.mpr
      exact ⟨by simp [Sub.refl], h.nodup.sublist List.filter_sublist⟩
    · intro a b ha hb ab
      simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at ha hb
      rcases ha with rfl | ⟨ha,_⟩ <;> rcases hb with rfl | ⟨hb,no⟩
      · rfl
      · exact False.elim (no ab)
      · exact False.elim (fresh ⟨_,ha,ab⟩)
      · exact h.eq ha hb ab

private theorem offer_subset (xs : List Graph) (g : Graph) : offer xs g ⊆ g :: xs := by
  unfold offer
  split
  · exact List.subset_cons_of_subset g (List.Subset.refl _)
  · exact List.cons_subset_cons g List.filter_sublist.subset

private theorem offer_covers (xs : List Graph) (g : Graph) : Covers (offer xs g) (g :: xs) := by
  unfold offer
  split
  · rename_i found
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact found
    · exact .of_mem ha
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .of_mem List.mem_cons_self
    by_cases ga : Sub g a
    · exact ⟨g,List.mem_cons_self,ga⟩
    · exact .of_mem (.tail _ (List.mem_filter.mpr ⟨ha,decide_eq_true ga⟩))

/-- Extend an existing antichain with new paths in a single left fold. -/
def reduce (seen extra : List Graph) : List Graph := extra.foldl offer seen

theorem reduce_singleton (g : Graph) : reduce [g] [g] = [g] := by
  have hit : Dominates [g] g := .of_mem (by simp)
  simp [reduce,offer,hit]

theorem reduce_antichain {seen : List Graph} (h : Antichain seen) (extra : List Graph) :
    Antichain (reduce seen extra) := by
  induction extra generalizing seen with
  | nil => exact h
  | cons g gs ih => exact ih (offer_antichain h g)

theorem reduce_subset (seen extra : List Graph) : reduce seen extra ⊆ seen ++ extra := by
  induction extra generalizing seen with
  | nil => simp [reduce]
  | cons g gs ih =>
    apply (ih (offer seen g)).trans
    intro a ha
    rcases List.mem_append.mp ha with old | rest
    · rcases List.mem_cons.mp (offer_subset seen g old) with rfl | mem
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (.tail _ rest)

theorem reduce_covers (seen extra : List Graph) : Covers (reduce seen extra) (seen ++ extra) := by
  induction extra generalizing seen with
  | nil => simpa [reduce] using Covers.refl seen
  | cons g gs ih =>
    apply (ih (offer seen g)).trans
    intro a ha
    by_cases rest : a ∈ gs
    · exact .of_mem (List.mem_append_right _ rest)
    have mem : a ∈ g :: seen := by
      simp only [List.mem_append, List.mem_cons] at ha ⊢
      exact ha.elim Or.inr (fun h => .inl (h.resolve_right rest))
    obtain ⟨b,hb,ba⟩ := offer_covers seen g a mem
    exact ⟨b,List.mem_append_left _ hb,ba⟩

#print axioms reduce_antichain
#print axioms reduce_subset
#print axioms reduce_covers
end Risp.HandlerGroup.SizeChange
