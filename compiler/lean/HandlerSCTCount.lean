import HandlerSCTLinear
import HandlerSCTROBDD

/-!
Connect the number of distinct nodes reported by the checker to the
linear pool of reachable decisions in the correlated family.
-/
namespace Risp.HandlerGroup.SizeChange.Correlated
open ROBDD

private theorem collect_mem (seen : Std.HashSet BDD) (d z : BDD) (hit : z ∈ collect seen d) :
    z ∈ seen ∨ Nodes d z := by
  induction d generalizing seen with
  | leaf => exact .inl hit
  | node v l r s il ir =>
    rw [collect] at hit
    split at hit
    · exact .inl hit
    rcases ir _ hit with prior | right
    · rcases il _ prior with start | left
      · rcases Std.HashSet.mem_insert.mp start with eq | old
        · exact .inr (.inl (beq_iff_eq.mp eq).symm)
        · exact .inl old
      · exact .inr (.inr (.inl left))
    · exact .inr (.inr (.inr right))

theorem walk (seen : Std.HashSet BDD) (xs : List (Key × BDD)) (z : BDD)
    (hit : z ∈ xs.foldl (fun a p => collect a p.2) seen) :
    z ∈ seen ∨ ∃ p ∈ xs, Nodes p.2 z := by
  induction xs generalizing seen with
  | nil => exact .inl hit
  | cons p ps ih =>
    rcases ih (collect seen p.2) hit with prior | ⟨q,hq,node⟩
    · exact (collect_mem seen p.2 z prior).imp_right fun node => ⟨p,List.mem_cons_self,node⟩
    · exact .inr ⟨q,.tail _ hq,node⟩

/-- Any table with the canonical root and possibly empty buckets
reports at most six decisions per pair plus two fixed decisions. -/
theorem count_bound (n : Nat) (s : Table)
    (roots : ∀ k, s.root k = diagram n ∨ s.root k = .leaf false) :
    s.nodeCount ≤ 6*n+2 := by
  rw [Table.nodeCount,Std.HashMap.fold_eq_foldl_toList,← Std.HashSet.length_toList]
  apply linear
  · exact Std.HashSet.distinct_toList.imp fun h eq =>
      Bool.eq_false_iff.mp h (beq_iff_eq.mpr eq)
  · intro z hz
    obtain ⟨⟨k,d⟩,mem,node⟩ := (walk ∅ s.data.toList z
      (Std.HashSet.mem_toList.mp hz)).resolve_left Std.HashSet.not_mem_empty
    have eq : s.root k = d := by
      rw [Table.root,Std.HashMap.getD_eq_getD_getElem?,
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem]
      rfl
    change Nodes d z at node
    rw [← eq] at node
    rcases roots k with main | empty
    · exact main ▸ node
    · rw [empty] at node
      contradiction

#print axioms count_bound
end Risp.HandlerGroup.SizeChange.Correlated
