import HandlerSCTPrefix

/-!
Cache certified lower bounds for the remaining tests. Two prefixes
with the same remaining tests may have different costs, but the same
completion costs. After exploring a prefix we know that no completion
beats the resulting incumbent. Subtract the prefix cost to obtain a
bound reusable across all prefix orders. A full cache drops new keys.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Suffix

abbrev Table := Std.HashMap (List Var) Nat

def capacity (n m : Nat) := n * (m+1)

def bound (t : Table) (rest : List Var) := t[rest]?.getD 0

def save (t : Table) (limit : Nat) (rest : List Var) (cost price : Nat) (failed : Bool) :=
  if failed then t
  else if t.size < limit ∨ rest ∈ t then t.insert rest (cost - price)
  else t

variable {ds : List BDD} {xs front rest tail : List Var} {t : Table}

/-- Each key carries a bound valid for every ordering of both parts.
The stored value never refers to an order, a frontier or a BDD. -/
structure Valid (ds : List BDD) (xs : List Var) (t : Table) : Prop where
  size : t.size ≤ capacity xs.length (count ds)
  stored : ∀ key value, t[key]? = some value →
    key.length ≤ xs.length ∧ value ≤ count ds ∧
    ∀ p q : List Var, (p ++ key).Perm xs → q.Perm key →
      value ≤ problem.cost (Space.finish ds p) q

theorem empty (ds : List BDD) (xs : List Var) : Valid ds xs {} :=
  ⟨by simp,by simp⟩

theorem Valid.lower (ok : Valid ds xs t) (perm : (front ++ rest).Perm xs)
    (pt : tail.Perm rest) :
    Sparse.price ds front + bound t rest ≤ problem.cost ds (front ++ tail) := by
  rw [Space.cost_append,Sparse.price,Sparse.capped_eq]
  refine Nat.add_le_add (Nat.min_le_right ..) ?_
  unfold bound
  cases hit : t[rest]? with
  | none => exact Nat.zero_le _
  | some v => exact (ok.stored _ _ hit).2.2 front tail perm pt

theorem Valid.save (h : Live ds xs) (ok : Valid ds xs t) (perm : (front ++ rest).Perm xs)
    {cost : Nat} {failed : Bool} (cap : cost ≤ count ds)
    (done : failed = false → ∀ q, q.Perm rest → cost ≤ problem.cost ds (front ++ q)) :
    Valid ds xs (Suffix.save t (capacity (front.length + rest.length) (count ds))
      rest cost (Sparse.price ds front) failed) := by
  have len := perm.length_eq
  rw [List.length_append] at len
  rw [len,Suffix.save]
  split
  · exact ok
  rename_i success
  split
  · rename_i space
    constructor
    · rw [Std.HashMap.size_insert]
      split
      · exact ok.size
      · exact space.resolve_right (by assumption)
    · intro key value hit
      rw [Std.HashMap.getElem?_insert] at hit
      split at hit
      · rename_i same
        obtain rfl := beq_iff_eq.mp same
        cases hit
        refine ⟨by omega,Nat.le_trans (Nat.sub_le ..) cap,?_⟩
        intro p q pp pq
        have eq := (List.perm_append_right_iff rest).mp (pp.trans perm.symm)
        rw [Space.suffix_cost (h.perm perm) eq]
        have low := done (Bool.eq_false_iff.mpr success) q pq
        rw [Space.cost_append] at low
        rw [Sparse.price,Sparse.capped_eq]
        omega
      · exact ok.stored _ _ hit
  · exact ok

def references (t : Table) := (t.toList.map fun e => e.1.length).sum

theorem Valid.references_bound (ok : Valid ds xs t) :
    references t ≤ xs.length * capacity xs.length (count ds) := by
  have aux (es : List (List Var × Nat)) (small : ∀ e ∈ es, e.1.length ≤ xs.length) :
      (es.map fun e => e.1.length).sum ≤ xs.length * es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ m => small _ (List.mem_cons_of_mem _ m)))
        (small _ List.mem_cons_self)
  apply Nat.le_trans (aux t.toList ?_)
  · rw [Std.HashMap.length_toList]
    exact Nat.mul_le_mul_left _ ok.size
  · rintro ⟨key,value⟩ mem
    exact (ok.stored key value (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem)).1

#print axioms Valid.lower
#print axioms Valid.save
#print axioms Valid.references_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Suffix
