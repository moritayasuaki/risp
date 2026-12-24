import HandlerSCTROBDD

/-!
Change the physical order of every root of a live graph table.
Origins in arcs stay logical. Only the test levels move. The same
permutation is used across buckets, so sharing between roots survives.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

variable {p q : Layout} {s t : Table} {m : Manager} {g : Graph}

/-- A fresh manager is used when exploring another order. When comparing
two orders, the earlier roots can instead be interned in the later manager. -/
def rebuild (r : Replacement) (s : Table) (m : Manager) : List Key → Table
  | [] => ⟨m,∅⟩
  | k :: ks =>
    let t := rebuild r s m ks
    let out := substitute r (s.root k) t.manager
    ⟨out.2,t.data.insert k out.1⟩

theorem rebuilt (r : Replacement) (s : Table) (hm : Good m) (keys : List Key) :
    let t := rebuild r s m keys
    Good t.manager ∧ (∀ k, Reduced (t.root k)) ∧
      ∀ k v, eval (t.root k) v = if k ∈ keys then eval (s.root k) (r.value v) else false := by
  induction keys with
  | nil =>
    refine ⟨hm,?_,?_⟩ <;> simp [rebuild,Table.root,Reduced,eval]
  | cons j ks ih =>
    let t := rebuild r s m ks
    obtain ⟨good,red,truth⟩ := ih
    obtain ⟨ok,rl,eq⟩ := substitute_spec r (s.root j) good
    have root (k : Key) : (rebuild r s m (j :: ks)).root k =
        if j = k then (substitute r (s.root j) t.manager).1 else t.root k := by
      simp only [t,Table.root,rebuild,Std.HashMap.getD_insert,beq_iff_eq]
    refine ⟨ok,fun k => ?_,fun k v => ?_⟩ <;> rw [root]
    · split
      · exact rl
      · exact red k
    · by_cases hit : j = k
      · subst k
        rw [if_pos rfl,if_pos List.mem_cons_self]
        exact eq v
      · rw [if_neg hit]
        simpa only [List.mem_cons,Ne.symm hit,false_or] using
          (show eval (t.root k) v = _ from truth k v)

def reorder (p q : Layout) (s : Table) (m : Manager := empty) :=
  rebuild (p.relabel q) s m s.data.keys

theorem reorder_spec (p q : Layout) (s : Table) (hm : Good m) :
    let t := reorder p q s m
    Good t.manager ∧ (∀ k, Reduced (t.root k)) ∧
      ∀ k v, eval (t.root k) (q.pull v) = eval (s.root k) (p.pull v) := by
  obtain ⟨ok,red,eq⟩ := rebuilt (p.relabel q) s hm s.data.keys
  refine ⟨ok,red,fun k v => ?_⟩
  rw [reorder,eq,Layout.relabel_value]
  split
  · rfl
  · rename_i h
    have miss : k ∉ s.data := fun hit => h (Std.HashMap.mem_keys.mpr hit)
    rw [Table.root,Std.HashMap.getD_eq_fallback miss,eval]

theorem reorder_represents (q : Layout) (hs : ValidAt p s) (hm : Good m) :
    Represents q (reorder p q s m) (MemberAt p s) := by
  obtain ⟨ok,red,eq⟩ := reorder_spec p q s hm
  exact ⟨ok,red,fun k v => by rw [eq,hs.query]⟩

theorem reorder_mem (p q : Layout) (s : Table) (hm : Good m) (g : Graph) :
    MemberAt q (reorder p q s m) g ↔ MemberAt p s g := by
  rw [MemberAt,MemberAt,(reorder_spec p q s hm).2.2]

/-- Physical equality of diagrams is only a valid fixed-point test
after aligning their orders. Always align the old roots to the new
order, so a better order is never undone for this test. -/
def sameAcross (p : Layout) (s : Table) (q : Layout) (t : Table) :=
  if p = q then same s t else same (reorder p q s t.manager) t

theorem sameAcross_iff (hs : ValidAt p s) (ht : ValidAt q t) :
    sameAcross p s q t = true ↔ ∀ g, MemberAt p s g ↔ MemberAt q t g := by
  unfold sameAcross
  split
  · rename_i eq
    subst p
    exact same_iff hs ht
  · rw [same_iff (reorder_represents q hs ht.good).valid ht]
    simp only [reorder_mem p q s ht.good]

theorem reorder_safe (q : Layout) (hs : ValidAt p s) (hm : Good m) :
    allSafe q (reorder p q s m) = allSafe p s := by
  apply Bool.eq_iff_iff.mpr
  rw [allSafe_iff (reorder_represents q hs hm).valid,allSafe_iff hs]
  simp only [reorder_mem p q s hm]

#print axioms reorder_spec
#print axioms reorder_safe
#print axioms sameAcross_iff
end Risp.HandlerGroup.SizeChange.ROBDD
