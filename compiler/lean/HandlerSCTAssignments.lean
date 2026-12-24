import HandlerSCTDisjoint

/-!
Look for a costly pair under arbitrary Boolean assignments. Traverse
restrictions depth first. A decision charged twice at a surviving
variable is also charged at least twice in the full order. This makes
pair witnesses from different assignments composable.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Assignments

open Disjoint

variable {ds es : List BDD} {xs ys drop : List Var} {u v : Var} {b : Bool}

/-- The expensive tests of any projection are a subset of those of
the full order. No agreement between different projections is needed. -/
theorem monotone (h : Live ds xs) (keep : Var → Bool)
    (he : Live es (xs.filter keep)) (untouched : ∀ v, keep v = true → v ∉ drop)
    (rel : Projection.Related ds es drop b) :
    extra es (xs.filter keep) ⊆ extra ds xs := by
  induction xs generalizing ds es with
  | nil => exact List.nil_subset _
  | cons v xs ih =>
    have tail : extra (advance ds v) xs ⊆ extra ds (v :: xs) := by
      rw [extra]
      split
      · exact List.subset_cons_of_subset _ (List.Subset.refl _)
      · exact List.Subset.refl _
    cases on : keep v with
    | false =>
      have gone : v ∉ (v :: xs).filter keep :=
        fun hv => Bool.noConfusion ((List.mem_filter.mp hv).2.symm.trans on)
      have next := Projection.skip h.red he rel gone
      rw [List.filter_cons_of_neg (by simp [on])] at he ⊢
      exact List.Subset.trans (ih h.step he next) tail
    | true =>
      rw [List.filter_cons_of_pos on] at he ⊢
      have next := Projection.step h.red he.red rel (untouched v on)
      have rest := List.Subset.trans (ih h.step he.step next) tail
      rw [extra]
      split
      · rename_i high
        have more := Nat.lt_of_lt_of_le high (Projection.charge h.red he.nd rel v)
        exact List.cons_subset.mpr ⟨by rw [extra,if_pos more]; exact List.mem_cons_self,rest⟩
      · exact rest

/-- Count the leaves inspected. Returning on the first witness saves
the entire sibling subtree. No list of assignments is constructed. -/
def scan (u v : Var) : List Var → List BDD → Bool × Nat
  | [], ds => (witness ds (support ds) u v false,1)
  | w :: ws, ds =>
    let a := scan u v ws (Projection.project ds [w] false)
    if a.1 then a else
      let t := scan u v ws (Projection.project ds [w] true)
      (t.1,a.2 + t.2)

def link (ds : List BDD) (xs : List Var) (u v : Var) :=
  (scan u v ((xs.erase u).erase v) ds).1

theorem scan_hit (h : Live ds xs) (p : ys.Perm xs) (mask : List Var)
    (found : (scan u v mask ds).1 = true) :
    u ∈ extra ds ys ∨ v ∈ extra ds ys := by
  induction mask generalizing ds xs ys with
  | nil =>
    have set : xs.Perm (support ds) := by
      apply List.perm_iff_count.mpr
      intro w
      rw [h.once.count,(support_nodup _).count]
      have iff := (h.support w).trans (support_iff h.red w).symm
      by_cases m : w ∈ xs
      · simp [m,iff.mp m]
      · simp [m,mt iff.mpr m]
    exact hit (h.perm set.symm) (p.trans set) found
  | cons w ws ih =>
    have child (c : Bool) (ok : (scan u v ws (Projection.project ds [w] c)).1 = true) :
        u ∈ extra ds ys ∨ v ∈ extra ds ys := by
      let es := Projection.project ds [w] c
      let keep := fun t => (support es).contains t
      have live := Projection.live h [w] c
      have order := Projection.perm h [w] c ys p
      have inheritCost := monotone (h.perm p) keep (live.perm order)
        (drop := [w]) (b := c)
        (fun _ mem => Projection.outside h [w] c (List.contains_iff_mem.mp mem))
        (fun _ mem => Projection.origin mem)
      exact (ih live order ok).imp (fun m => inheritCost m) (fun m => inheritCost m)
    simp only [scan] at found
    split at found
    · exact child false found
    · exact child true found

theorem forces (h : Live ds xs) (p : ys.Perm xs) (u v : Var) (ok : link ds xs u v = true) :
    u ∈ extra ds ys ∨ v ∈ extra ds ys :=
  scan_hit h p ((xs.erase u).erase v) ok

theorem leaves (u v : Var) (mask : List Var) (ds : List BDD) :
    (scan u v mask ds).2 ≤ 2^mask.length := by
  induction mask generalizing ds with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have left := ih (Projection.project ds [w] false)
    have right := ih (Projection.project ds [w] true)
    simp only [scan,List.length_cons,Nat.pow_succ]
    split <;> (try dsimp only) <;> omega

/-- Peak number of simultaneous root references along any assignment
path. Both branches share the parent but never keep a sibling forest. -/
def peak : List Var → List BDD → Nat
  | [], ds => ds.length
  | w :: ws, ds => ds.length + max (peak ws (Projection.project ds [w] false))
    (peak ws (Projection.project ds [w] true))

theorem peak_bound (mask : List Var) (ds : List BDD) :
    peak mask ds ≤ (mask.length+1) * ds.length := by
  induction mask generalizing ds with
  | nil => simp [peak]
  | cons w ws ih =>
    have one (b : Bool) := Nat.le_trans (ih (Projection.project ds [w] b))
      (Nat.mul_le_mul_left _ (Projection.length_le ..))
    rw [peak,List.length_cons,Nat.succ_mul,Nat.add_comm ds.length]
    exact Nat.add_le_add (Nat.max_le.mpr ⟨one false,one true⟩) (Nat.le_refl _)

/-- Every root remains a restriction of an original root. -/
theorem small {m : Nat} (h : Space.Small m ds) (w : Var) (b : Bool) :
    Space.Small m (Projection.project ds [w] b) := by
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := Projection.origin he
    exact cofactor_reduced w b (h.1 _ hd)
  · intro e he
    obtain ⟨d,hd,rfl⟩ := Projection.origin he
    exact Nat.le_trans (Space.cofactor_size w b (h.1 _ hd)) (h.2 _ hd)

/-- The plan compares at most n(n−1)/2 pairs. Each search inspects
at most 2^n leaves and keeps at most (n+1)r root references. -/
theorem resources (ds : List BDD) (xs : List Var) :
    let n := xs.length
    probes (link ds xs) xs ≤ n * (n-1) ∧
    ∀ u v, let mask := (xs.erase u).erase v
      (scan u v mask ds).2 ≤ 2^n ∧ peak mask ds ≤ (n+1)*ds.length := by
  intro n
  constructor
  · have bound := probe_bound (link ds xs) xs
    dsimp only [n]
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  intro u v mask
  have size : mask.length ≤ n :=
    List.Sublist.length_le (List.erase_sublist.trans List.erase_sublist)
  exact ⟨Nat.le_trans (leaves ..) (Nat.pow_le_pow_right (by decide) size),
    Nat.le_trans (peak_bound ..) (Nat.mul_le_mul_right _ (Nat.add_le_add_right size _))⟩

def solve (ds : List BDD) (xs : List Var) :=
  tryPlan ds xs (link ds xs)

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (found : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 :=
  optimal_of h sorted (link ds xs) (fun _ p => forces h p) found

#print axioms optimal
#print axioms resources
#print axioms forces
#print axioms leaves
#print axioms peak_bound
#print axioms small
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Assignments
