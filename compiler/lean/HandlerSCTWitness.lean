import HandlerSCTMatching

/-!
For each decision charged by an order, follow one nonterminal child
when possible. Its first active test can be found in the whole order,
even when the decision itself appeared several levels below the roots.
This lets successive decisions use the same order for comparisons.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Witness

def child (d : BDD) (v : Var) : BDD :=
  if (Matching.label (cofactor v false d)).isSome then cofactor v false d
  else cofactor v true d

def pick (xs : List Var) (d : BDD) : BDD :=
  match xs with
  | [] => d
  | v :: vs => if active v d then child d v else pick vs d

variable {ds : List BDD} {xs : List Var} {d : BDD}

/-- A decision can depend only on tests that have not yet been removed. -/
private theorem remaining (h : Live ds xs) (mem : d ∈ Matching.paid ds xs)
    (v : Var) (on : active v d = true) : v ∈ xs := by
  induction xs generalizing ds with
  | nil => simp [Matching.paid] at mem
  | cons u us ih =>
    rw [Matching.paid] at mem
    rcases List.mem_append.mp mem with now | later
    · have hd := (List.mem_filter.mp now).1
      exact (h.support v).mpr ⟨_,hd,(depends_iff (h.red d hd) v).mpr (of_decide_eq_true on)⟩
    · exact List.mem_cons_of_mem _ (ih h.step later)

private theorem skip (h : Live ds (v :: xs)) (mem : d ∈ Matching.paid (advance ds v) xs) :
    active v d = false := by
  exact Bool.eq_false_iff.mpr fun on => (List.nodup_cons.mp h.once).1 (remaining h.step mem v on)

theorem paid (h : Live ds xs) (mem : d ∈ Matching.paid ds xs)
    (node : (Matching.label (pick xs d)).isSome) : pick xs d ∈ Matching.paid ds xs := by
  induction xs generalizing ds with
  | nil => simp [Matching.paid] at mem
  | cons v vs ih =>
    rw [Matching.paid] at mem ⊢
    apply List.mem_append.mpr
    right
    rcases List.mem_append.mp mem with now | later
    · obtain ⟨hd,on⟩ := List.mem_filter.mp now
      apply (Matching.paid_root h.step _ node).1
      apply (mem_advance h.red).mpr
      refine ⟨d,hd,?_⟩
      simp only [pick,on,if_true,child]
      split
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    · simp only [pick,skip h later,Bool.false_eq_true,if_false] at node ⊢
      exact ih h.step later node

theorem witness (h : Live ds xs) (mem : d ∈ Matching.paid ds xs) :
    ∃ v ∈ xs, active v d = true ∧ child d v = pick xs d ∧
      ∀ w ∈ xs, active w d = true → w ≠ v → xs.idxOf v < xs.idxOf w := by
  induction xs generalizing ds with
  | nil => simp [Matching.paid] at mem
  | cons u us ih =>
    rw [Matching.paid] at mem
    rcases List.mem_append.mp mem with now | later
    · have on := (List.mem_filter.mp now).2
      refine ⟨u,List.mem_cons_self,on,by simp [pick,on],?_⟩
      intro w _ _ ne
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne.symm]
    · obtain ⟨v,hv,on,eq,first⟩ := ih h.step later
      have off := skip h later
      refine ⟨v,List.mem_cons_of_mem _ hv,on,by simp [pick,off,eq],?_⟩
      intro w hw act ne
      have nu : u ≠ v := by rintro rfl; simp [off] at on
      have nw : u ≠ w := by rintro rfl; simp [off] at act
      have small := first w ((List.mem_cons.mp hw).resolve_left nw.symm) act ne
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr nu,beq_eq_false_iff_ne.mpr nw,small]

#print axioms paid
#print axioms witness
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Witness
