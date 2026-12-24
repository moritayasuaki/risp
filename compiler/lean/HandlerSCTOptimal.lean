import HandlerSCTReorder
import HandlerSCTShannon
import HandlerSCTMemo
import HandlerSCTAdaptive

/-!
Optimal ordering of a shared table. On connected inputs try sparse
prefix orders, then a lower bound certificate on overflow. Use balanced
search for unresolved cases. Translate the winner one layer at a time.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

variable {t : Table} {xs : List Var} {d : BDD}

/-- Include the default root of missing keys. Terminals cost nothing. -/
def roots (t : Table) := (BDD.leaf false :: t.data.toList.map Prod.snd).eraseDups

theorem mem_roots (t : Table) (d : BDD) :
    d ∈ roots t ↔ d = .leaf false ∨ ∃ k, t.root k = d := by
  rw [roots,List.mem_eraseDups,List.mem_cons,List.mem_map]
  by_cases ne : d = .leaf false
  · simp [ne]
  simp only [ne,false_or]
  constructor
  · rintro ⟨⟨k,e⟩,mem,rfl⟩
    refine ⟨k,?_⟩
    rw [Table.root,Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem]
    rfl
  · rintro ⟨k,eq⟩
    rw [Table.root,Std.HashMap.getD_eq_getD_getElem?] at eq
    cases h : t.data[k]? with
    | none => rw [h] at eq; exact (ne eq.symm).elim
    | some e =>
      rw [h] at eq
      exact ⟨(k,e),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,eq⟩

theorem root_mem (t : Table) (k : Key) : t.root k ∈ roots t :=
  (mem_roots t _).mpr (.inr ⟨k,rfl⟩)

theorem count_roots (t : Table) : count (roots t) = t.nodeCount := by
  rw [count_table,← count_add_false (t.data.toList.map Prod.snd)]
  exact count_congr fun _ => List.mem_eraseDups

def variables (t : Table) := support (roots t)

theorem live (h : ∀ k, Reduced (t.root k)) : Live (roots t) (variables t) := by
  have red : ∀ d ∈ roots t, Reduced d := by
    intro d mem
    rcases (mem_roots t _).mp mem with rfl | ⟨k,rfl⟩
    · trivial
    · exact h k
  exact ⟨unique_list _, red, support_nodup _, support_iff red⟩

/-- Only the winning layers are rebuilt. A single layer map is shared
by every key, including keys whose input diagrams are identical. -/
def arrange (t : Table) (xs : List Var) : Table :=
  let layer := Space.assemble 0 xs (roots t)
  ⟨empty,t.data.map (fun _ d => Space.lookup layer d)⟩

private theorem build_false (xs : List Var) (nd : xs.Nodup) :
    build 0 xs (.leaf false) = .leaf false := by
  have h : Framed (.leaf false) xs := ⟨trivial, by simp [Depends,eval]⟩
  exact canonical (build_reduced ..) trivial fun f => eval_build 0 nd h f

theorem arrange_root (h : Live (roots t) xs) (k : Key) :
    (arrange t xs).root k = build 0 xs (t.root k) := by
  have eq := Space.assemble_eq h 0 (root_mem t k)
  rw [arrange,Table.root,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_map]
  simp only [Table.root,Std.HashMap.getD_eq_getD_getElem?] at eq ⊢
  cases hit : t.data[k]? with
  | none => exact (build_false xs h.once).symm
  | some d => rw [hit] at eq; exact eq

theorem arrange_spec (h : Live (roots t) xs) (k : Key) :
    Reduced ((arrange t xs).root k) ∧
    ∀ f, eval ((arrange t xs).root k) f = eval (t.root k) (fun x => f (rank 0 xs x)) := by
  rw [arrange_root h]
  exact ⟨build_reduced ..,eval_build 0 h.once (h.framed (root_mem t k))⟩

theorem arrange_eval (h : Live (roots t) xs) (k : Key) (f : Var → Bool) :
    eval ((arrange t xs).root k) (pull 0 xs f) = eval (t.root k) f := by
  rw [arrange_root h,eval_pull 0 h.once (h.framed (root_mem t k))]

private theorem roots_map (h : Live (roots t) xs) (d : BDD) :
    d ∈ roots (arrange t xs) ↔ d ∈ (roots t).map (build 0 xs) := by
  rw [mem_roots,List.mem_map]
  constructor
  · rintro (rfl | ⟨k,rfl⟩)
    · exact ⟨.leaf false,(mem_roots t _).mpr (.inl rfl),build_false _ h.once⟩
    · exact ⟨_,root_mem t k,(arrange_root h k).symm⟩
  · rintro ⟨e,mem,rfl⟩
    rcases (mem_roots t _).mp mem with rfl | ⟨k,rfl⟩
    · exact .inl (build_false _ h.once)
    · exact .inr ⟨k,arrange_root h k⟩

def search (t : Table) :=
  let ds := roots t
  Adaptive.solve ds (support ds)

theorem search_bound (h : ∀ k, Reduced (t.root k)) :
    Adaptive.Bounds (search t) (variables t).length (roots t).length t.nodeCount := by
  rw [← count_roots]
  exact Adaptive.bounds (live h) (support_sorted _)

theorem best {t : Table} (h : ∀ k, Reduced (t.root k)) :
    Live (roots t) (search t).order :=
  (live h).perm (Adaptive.optimal (live h) (support_sorted _)).1

theorem measured (h : Live (roots t) xs) :
    (arrange t xs).nodeCount = problem.cost (roots t) xs := by
  rw [← count_roots,cost_eq h 0]
  exact count_congr (roots_map h)

/-- A competitor may use any other implementation of reduced diagrams.
It must encode all roots in the same proposed order for every valuation. -/
def Encodes (t : Table) (xs : List Var) (u : Table) : Prop :=
  ∀ k, Reduced (u.root k) ∧
    ∀ f, eval (u.root k) f = eval (t.root k) (fun x => f (rank 0 xs x))

theorem unique_count {u : Table} (h : Live (roots t) xs) (eq : Encodes t xs u) :
    u.nodeCount = (arrange t xs).nodeCount := by
  have same (k) : u.root k = (arrange t xs).root k :=
    canonical (eq k).1 (arrange_spec h k).1 fun f =>
      ((eq k).2 f).trans ((arrange_spec h k).2 f).symm
  rw [← count_roots,← count_roots]
  apply count_congr
  simp only [mem_roots,same,iff_self,implies_true]

/-- A global minimum over individual Boolean variables shared across
the entire table. The measured cost includes no terminals or cache entries. -/
theorem optimal (h : ∀ k, Reduced (t.root k)) :
    let a := search t
    let u := arrange t a.order
    a.order.Perm (variables t) ∧ Encodes t a.order u ∧
    u.nodeCount = a.cost ∧ u.nodeCount ≤ t.nodeCount ∧
    ∀ ys, ys.Perm (variables t) → ∀ other, Encodes t ys other → u.nodeCount ≤ other.nodeCount := by
  obtain ⟨perm,reported,minimum⟩ := Adaptive.optimal (live h) (support_sorted _)
  have score : (arrange t (search t).order).nodeCount = (search t).cost :=
    (measured (best h)).trans reported.symm
  refine ⟨perm,arrange_spec (best h),score,?_,?_⟩
  · rw [score,← count_roots,← baseline (live h) (support_sorted _)]
    exact minimum _ .rfl
  · intro ys p other eq
    rw [score,unique_count ((live h).perm p) eq,measured ((live h).perm p)]
    exact minimum _ p

/-- Agreement on the minimum with the previous permutation search.
The latter is a reference only and never runs on the production path. -/
theorem cost_eq_branch_bound (h : ∀ k, Reduced (t.root k)) :
    (search t).cost = (problem.solve (roots t) (variables t)).cost := by
  obtain ⟨perm,score,small⟩ := Adaptive.optimal (live h) (support_sorted _)
  obtain ⟨old,prior,least⟩ := live_optimal (live h)
  exact Nat.le_antisymm (Nat.le_trans (small _ old) (Nat.le_of_eq prior.symm))
    (Nat.le_trans (least _ perm) (Nat.le_of_eq score.symm))

/-- The memo table is a reference in this theorem only. -/
theorem cost_eq_dp (h : ∀ k, Reduced (t.root k)) :
    (search t).cost = (DP.solve (roots t) (variables t)).cost := by
  obtain ⟨perm,score,small⟩ := Adaptive.optimal (live h) (support_sorted _)
  obtain ⟨old,prior,least⟩ := DP.optimal (live h) (support_sorted _)
  exact Nat.le_antisymm (Nat.le_trans (small _ old) (Nat.le_of_eq prior.symm))
    (Nat.le_trans (least _ perm) (Nat.le_of_eq score.symm))

#print axioms cost_eq_dp
#print axioms search_bound
#print axioms cost_eq_branch_bound
#print axioms arrange_eval
#print axioms measured
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
