import HandlerSCTBranchBound
import HandlerSCTWork

/-!
Erasing selected variables preserves the order of the initial support.
Each remaining subset therefore has a canonical list key. Counting all
keep/drop choices bounds the memo table, even when some keys are skipped.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP

theorem sublist_unique {xs ys zs : List Var} (nd : xs.Nodup)
    (sy : ys.Sublist xs) (sz : zs.Sublist xs) (perm : ys.Perm zs) : ys = zs := by
  induction xs generalizing ys zs with
  | nil => exact (List.sublist_nil.mp sy).trans (List.sublist_nil.mp sz).symm
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp sy with left | ⟨ys,rfl,left⟩ <;>
      rcases List.sublist_cons_iff.mp sz with right | ⟨zs,rfl,right⟩
    · exact ih rest left right perm
    · exact False.elim (fresh (left.subset (perm.symm.subset List.mem_cons_self)))
    · exact False.elim (fresh (right.subset (perm.subset List.mem_cons_self)))
    · exact congrArg (x :: ·) (ih rest left right perm.cons_inv)

/-- A counting device for the proof. The optimizer only builds keys it visits. -/
private def choices : List Var → List (List Var)
  | [] => [[]]
  | x :: xs =>
    let tail := choices xs
    tail ++ tail.map (x :: ·)

private theorem choices_length (xs : List Var) : (choices xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [choices,ih,Nat.pow_succ,Nat.mul_two]

private theorem mem_choices {xs ys : List Var} (h : ys.Sublist xs) : ys ∈ choices xs := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons _ _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- A finite cover for reasoning about storage. No optimizer materializes it. -/
theorem sublist_cover (xs : List Var) :
    ∃ keys : List (List Var), keys.length = 2^xs.length ∧ ∀ ys, ys.Sublist xs → ys ∈ keys :=
  ⟨choices xs,choices_length xs,fun _ h => mem_choices h⟩

theorem size_bound {α : Type} (xs : List Var) (t : Std.HashMap (List Var) α)
    (sub : ∀ ys ∈ t, ys.Sublist xs) : t.size ≤ 2 ^ xs.length := by
  rw [← Std.HashMap.length_keys,← choices_length]
  exact size_le t.nodup_keys fun ys hy => mem_choices (sub ys (Std.HashMap.mem_keys.mp hy))

/-- An original root can produce at most one residual for each assignment
to the variables already removed. -/
def weight (n : Nat) (xs : List Var) : Nat := 2 ^ (n - xs.length)

/-- At each test we either keep it or fix its value to false or true.
The offset counts variables already fixed outside this subproblem. -/
private theorem choices_weight (xs : List Var) (offset : Nat) :
    ((choices xs).map (weight (offset + xs.length))).sum = 3 ^ xs.length * 2 ^ offset := by
  induction xs generalizing offset with
  | nil => simp [choices,weight]
  | cons x xs ih =>
    have keep : (weight (offset + xs.length + 1) ∘ (x :: ·)) =
        weight (offset + xs.length) := by
      funext ys
      simp [weight]
    rw [choices,List.length_cons,← Nat.add_assoc,List.map_append,List.sum_append,
      List.map_map,keep,ih offset,show offset + xs.length + 1 = offset + 1 + xs.length by omega,
      ih (offset+1),Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm _ 3]
    omega

private theorem sum_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum :=
  (p.map f).foldr_eq' (f := Nat.add) (fun _ _ _ _ _ => Nat.add_left_comm ..) 0

private theorem sum_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (f g : α → Nat) (k : Nat)
    (le : ∀ x ∈ xs, f x ≤ k * g x) : (xs.map f).sum ≤ k * (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have subset : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    rw [sum_perm (List.perm_cons_erase (sub List.mem_cons_self)) g,
      List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (le x List.mem_cons_self)
      (ih tail subset (fun y hy => le y (List.mem_cons_of_mem _ hy)))

/-- Sum a per-subproblem cost over each key at most once. -/
theorem weighted_bound {α : Type} (xs : List Var) (t : Std.HashMap (List Var) α)
    (sub : ∀ ys ∈ t, ys.Sublist xs) (bound : Nat) (cost : List Var → Nat)
    (le : ∀ ys ∈ t, cost ys ≤ bound * weight xs.length ys) :
    (t.keys.map cost).sum ≤ bound * 3 ^ xs.length := by
  have all : ((choices xs).map (weight xs.length)).sum = 3 ^ xs.length := by
    simpa using choices_weight xs 0
  rw [← all]
  exact sum_le t.nodup_keys (fun ys hy => mem_choices (sub ys (Std.HashMap.mem_keys.mp hy)))
    cost _ bound (fun ys hy => le ys (Std.HashMap.mem_keys.mp hy))

theorem weight_bound {α : Type} (xs : List Var) (t : Std.HashMap (List Var) α)
    (sub : ∀ ys ∈ t, ys.Sublist xs) :
    (t.keys.map (weight xs.length)).sum ≤ 3 ^ xs.length := by
  simpa using weighted_bound xs t sub 1 (weight xs.length) (by simp)

#print axioms sublist_unique
#print axioms size_bound
#print axioms weighted_bound
#print axioms weight_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP
