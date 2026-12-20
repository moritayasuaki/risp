import HandlerSCTSparse

/-!
A sparse entry retains a subset key and a permutation of that subset.
The pricing calls at a visit use temporary frontiers only. For a subset
of size k, pick compares k candidates with their incumbents and visit
makes one more comparison against the original order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

variable {ds : List BDD} {vars xs : List Var} {limit : Nat} {s : State}

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (m : Nat)
    (le : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ m * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (m * _)]
    exact Nat.add_le_add (le x List.mem_cons_self)
      (ih fun y hy => le y (List.mem_cons_of_mem _ hy))

/-- Count variable references directly in the key and value of each entry,
without assuming any sharing of their list cells. -/
def references (t : Table) :=
  (t.toList.map fun entry => entry.1.length + entry.2.length).sum

theorem Safe.references_bound (safe : Safe ds vars limit s) :
    references s.table ≤ 2 * vars.length * limit := by
  refine Nat.le_trans (sum_bound s.table.toList _ (2 * vars.length) ?_)
    (Nat.mul_le_mul_left _ (by rw [Std.HashMap.length_toList]; exact safe.size))
  rintro ⟨ys,order⟩ entry
  have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp entry
  have mem := Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hit]; rfl)
  obtain ⟨sub,_,best⟩ := safe.stored ys mem
  have perm : order.Perm ys := by simpa only [lookup,hit,Option.getD_some] using best.1
  change ys.length + order.length ≤ 2 * vars.length
  rw [perm.length_eq,← Nat.two_mul]
  exact Nat.mul_le_mul_left _ sub.length_le

theorem run_references (h : Live ds vars) (limit : Nat) :
    references (run ds vars limit).table ≤ 2 * vars.length * limit :=
  (run_spec h limit).1.references_bound

theorem Safe.lookup_perm (safe : Safe ds vars limit s) (ys : List Var) :
    (lookup s.table ys).Perm ys := by
  by_cases mem : ys ∈ s.table
  · exact (safe.stored ys mem).2.2.1
  · rw [lookup,Std.HashMap.getElem?_eq_none mem,Option.getD_none]

/-- Proof-only list of the two price arguments at each comparison.
The executable evaluates them sequentially. -/
private def pickOrders (ds : List BDD) (t : Table) (xs : List Var) :
    List Var → List (List Var)
  | [] => []
  | v :: vs => candidate t xs v :: pick ds t xs vs :: pickOrders ds t xs vs

private theorem pick_orders (safe : Safe ds vars limit s) (vs : List Var)
    (sub : vs ⊆ xs) :
    (pick ds s.table xs vs).Perm xs ∧
    (pickOrders ds s.table xs vs).length = 2 * vs.length ∧
    ∀ ys ∈ pickOrders ds s.table xs vs, ys.Perm xs := by
  induction vs with
  | nil => exact ⟨.rfl,rfl,by simp [pickOrders]⟩
  | cons v vs ih =>
    obtain ⟨prior,len,rest⟩ := ih fun _ hx => sub (List.mem_cons_of_mem _ hx)
    have next : (candidate s.table xs v).Perm xs :=
      ((safe.lookup_perm (xs.erase v)).append_right [v]).trans
        (List.perm_append_comm.trans (List.perm_cons_erase (sub List.mem_cons_self)).symm)
    rw [pickOrders,List.length_cons,List.length_cons,List.length_cons,len,Nat.mul_succ]
    refine ⟨?_,rfl,?_⟩
    · rw [pick]
      split <;> assumption
    · intro ys hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact next
      rcases List.mem_cons.mp hy with rfl | hy
      · exact prior
      exact rest _ hy

def visitOrders (ds : List BDD) (xs : List Var) (s : State) :=
  if s.overflow then [] else
    pick ds s.table xs xs :: xs :: pickOrders ds s.table xs xs

theorem Safe.visit_orders (safe : Safe ds vars limit s) (xs : List Var) :
    (visitOrders ds xs s).length ≤ 2 * xs.length + 2 ∧
      ∀ ys ∈ visitOrders ds xs s, ys.Perm xs := by
  obtain ⟨best,len,rest⟩ := pick_orders (xs := xs) safe xs (fun _ h => h)
  unfold visitOrders
  split
  · simp
  rw [List.length_cons,List.length_cons,len]
  refine ⟨Nat.le_refl _,?_⟩
  intro ys hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact best
  rcases List.mem_cons.mp hy with rfl | hy
  · exact .rfl
  exact rest _ hy

/-- Total level splits, productive cofactor misses, and charged frontier
references at a single visit, including both final price evaluations. -/
theorem visit_resources (h : Live ds vars) (safe : Safe ds vars limit s)
    (sub : xs.Sublist vars) :
    let orders := visitOrders ds xs s
    let n := vars.length
    let width := ds.length + count ds
    let p := fun ys => cappedProfile ds ys (count ds)
    orders.length ≤ 2*n + 2 ∧
    (orders.map fun ys => (p ys).steps).sum ≤ n * (2*n + 2) ∧
    (orders.map fun ys => (p ys).misses).sum ≤ n * (width * count ds) * (2*n + 2) ∧
    (orders.map fun ys => (p ys).roots).sum ≤ (3*n + 1) * width * (2*n + 2) := by
  intro orders n width p
  obtain ⟨size,perms⟩ := safe.visit_orders xs
  have len : orders.length ≤ 2*n + 2 :=
    Nat.le_trans size (Nat.add_le_add_right (Nat.mul_le_mul_left _ sub.length_le) _)
  have cap (ys) (mem : ys ∈ orders) : ys.length ≤ n :=
    Nat.le_trans (Nat.le_of_eq (perms ys mem).length_eq) sub.length_le
  refine ⟨len,?_,?_,?_⟩
  · refine Nat.le_trans (sum_bound orders _ n ?_) (Nat.mul_le_mul_left _ len)
    exact fun ys mem => Nat.le_trans (capped_resources h ys (Nat.le_refl _)).2.1 (cap ys mem)
  · refine Nat.le_trans (sum_bound orders _ _ ?_) (Nat.mul_le_mul_left _ len)
    intro ys mem
    exact Nat.le_trans (capped_resources h ys (Nat.le_refl _)).2.2.2.2
      (Nat.mul_le_mul_right _ (cap ys mem))
  · refine Nat.le_trans (sum_bound orders _ _ ?_) (Nat.mul_le_mul_left _ len)
    intro ys mem
    exact Nat.le_trans (capped_resources h ys (Nat.le_refl _)).2.2.1
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cap ys mem)) _))

#print axioms Safe.references_bound
#print axioms run_references
#print axioms Safe.visit_orders
#print axioms visit_resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
