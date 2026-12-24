import HandlerSCTBarrierChain
import HandlerSCTOptimal

/-!
A concrete four-entry ROBDD table for the ordering lower bound.
The extracted roots also include the default false terminal.
Their membership and count are independent of hash iteration order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

private def label (name : String) (xs : List Var) : Key :=
  ⟨name,"out",xs.length + 1⟩

def table (x z : Var) (xs : List Var) : Table :=
  let start : Std.HashMap Key BDD := ∅
  let pos := start.insert (label "positive" xs) (chain true xs)
  let neg := pos.insert (label "negative" xs) (chain false xs)
  let main := neg.insert (label "head" xs) (atom x)
  ⟨empty,main.insert (label "separate" xs) (atom z)⟩

private theorem values (x z : Var) (xs : List Var) (d : BDD) :
    d ∈ Exact.roots (table x z xs) ↔ d ∈ .leaf false :: (roots x xs ++ [atom z]) := by
  rw [mem_roots]
  simp only [roots,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false]
  constructor
  · rintro (rfl | ⟨k,eq⟩)
    · exact .inl rfl
    · rw [← eq]
      simp only [table,Table.root,Std.HashMap.getD_eq_getD_getElem?,
        Std.HashMap.getElem?_insert,Std.HashMap.getElem?_empty]
      repeat' first | split | simp
  · rintro (rfl | (rfl | rfl | rfl) | rfl)
    · exact .inl rfl
    case' mpr.inr.inl.inl => refine .inr ⟨label "positive" xs,?_⟩
    case' mpr.inr.inl.inr.inl => refine .inr ⟨label "negative" xs,?_⟩
    case' mpr.inr.inl.inr.inr => refine .inr ⟨label "head" xs,?_⟩
    case' mpr.inr.inr => refine .inr ⟨label "separate" xs,?_⟩
    all_goals
      simp only [table,Table.root,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert]
      simp [label]

variable {x z : Var} {xs : List Var}

theorem table_perm (s : ((x::xs) ++ [z]).Pairwise Before) (many : 1 ≤ xs.length) :
    (Exact.roots (table x z (x::xs))).Perm (.leaf false :: (roots x (x::xs) ++ [atom z])) := by
  have h := forest_live s many
  have nd : (BDD.leaf false :: (roots x (x::xs) ++ [atom z])).Nodup :=
    List.nodup_cons.mpr ⟨by simp [roots,atom,chain_true,chain_false],h.nd⟩
  have uniq : (Exact.roots (table x z (x::xs))).Nodup := unique_list _
  apply List.perm_iff_count.mpr
  intro d
  rw [uniq.count,nd.count]
  simp only [values]

theorem table_live (s : ((x::xs) ++ [z]).Pairwise Before) (many : 1 ≤ xs.length) :
    Live (Exact.roots (table x z (x::xs))) ((x::xs) ++ [z]) := by
  have h := forest_live s many
  refine ⟨unique_list _,?_,h.once,?_⟩
  · intro d hd
    rcases List.mem_cons.mp ((values ..).mp hd) with rfl | mem
    · trivial
    · exact h.red d mem
  · intro v
    have off : ¬Depends (.leaf false) v := by simp [Depends,eval]
    simp only [values,List.mem_cons,or_and_right,exists_or,exists_eq_left,off,false_or]
    exact h.support v

theorem table_nodes (s : ((x::xs) ++ [z]).Pairwise Before) (many : 1 ≤ xs.length) :
    (table x z (x::xs)).nodeCount = 2*(x::xs).length + 2 := by
  rw [← count_roots,count_congr (values x z (x::xs)),count_add_false,forest_nodes s many]

#print axioms table_perm
#print axioms table_live
#print axioms table_nodes
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
