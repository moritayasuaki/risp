import HandlerSCTResidual

/-!
For a fixed forest the remaining variables determine all of the residual
functions. Two paths to the same subset can have different prefix charges
and different root enumeration orders. Their costs for any suffix agree.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP

variable {roots ds es : List BDD} {vars xs : List Var} {v : Var}

/-- Fix the tests already removed from the original support. -/
private def restrict (vars xs : List Var) (fixed f : Var → Bool) : Var → Bool :=
  fun x => if x ∈ vars ∧ x ∉ xs then fixed x else f x

private theorem restrict_step (nd : xs.Nodup) (sub : xs ⊆ vars) (mem : v ∈ xs)
    (fixed f : Var → Bool) (b : Bool) :
    restrict vars xs fixed (assign f v b) =
      restrict vars (xs.erase v) (assign fixed v b) f := by
  funext x
  by_cases eq : x = v
  · subst x
    simp [restrict,assign,mem,sub mem,nd.not_mem_erase]
  · simp [restrict,assign,eq,List.mem_erase_of_ne eq]

/-- Both directions matter. Each stored root arises by restricting an
original root, and every restriction occurs among the stored roots. -/
structure Reachable (roots : List BDD) (vars : List Var) (ds : List BDD) (xs : List Var) : Prop where
  live : Live ds xs
  sublist : xs.Sublist vars
  sound : ∀ d ∈ ds, ∃ r ∈ roots, ∃ fixed, ∀ f, eval d f = eval r (restrict vars xs fixed f)
  complete : ∀ r ∈ roots, ∀ fixed, ∃ d ∈ ds, ∀ f, eval d f = eval r (restrict vars xs fixed f)
  /-- One residual per original root and assignment to the removed tests, at most. -/
  width_bound : ds.length ≤ roots.length * 2^(vars.length - xs.length)

theorem initial (h : Live roots vars) : Reachable roots vars roots vars := by
  have eq (fixed f) : restrict vars vars fixed f = f := by
    funext x
    simp [restrict]
  exact ⟨h,List.Sublist.refl _,fun r hr => ⟨r,hr,fun _ => false,fun f => by rw [eq]⟩,
    fun r hr _ => ⟨r,hr,fun f => by rw [eq]⟩,by simp⟩

private theorem advance_width (ds : List BDD) (v : Var) :
    (advance ds v).length ≤ ds.length * 2 := by
  have sub : advance ds v ⊆ ds.flatMap (fork v) := fun _ h => List.mem_eraseDups.mp h
  apply Nat.le_trans (size_le (unique_list _) sub)
  clear sub
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have short : (fork v d).length ≤ 2 := by unfold fork; split <;> simp
    omega

theorem Reachable.step (h : Reachable roots vars ds xs) (mem : v ∈ xs) :
    Reachable roots vars (problem.step ds v).2 (xs.erase v) := by
  rw [problem_step]
  have split := restrict_step h.live.once h.sublist.subset mem
  refine ⟨(h.live.perm (List.perm_cons_erase mem).symm).step,List.erase_sublist.trans h.sublist,?_,?_,?_⟩
  · intro e he
    obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.live.red).mp he
    obtain ⟨r,hr,fixed,eq⟩ := h.sound d hd
    refine ⟨r,hr,assign fixed v b,fun f => ?_⟩
    rw [cofactor_eval _ _ (h.live.red d hd),eq,split]
  · intro r hr fixed
    obtain ⟨d,hd,eq⟩ := h.complete r hr fixed
    have keep : assign fixed v (fixed v) = fixed := by
      funext x
      by_cases same : x = v <;> simp [assign,same]
    refine ⟨cofactor v (fixed v) d,(mem_advance h.live.red).mpr ⟨d,hd,_,rfl⟩,fun f => ?_⟩
    rw [cofactor_eval _ _ (h.live.red d hd),eq,split,keep]
  · have depth : vars.length - (xs.erase v).length = (vars.length - xs.length) + 1 := by
      have := h.sublist.length_le
      have := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem mem]
      omega
    rw [depth,Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.le_trans (advance_width ds v) (Nat.mul_le_mul_right _ h.width_bound)

private theorem Reachable.subset (h : Reachable roots vars ds xs)
    (g : Reachable roots vars es xs) : ds ⊆ es := by
  intro d hd
  obtain ⟨r,hr,fixed,eq⟩ := h.sound d hd
  obtain ⟨e,he,same⟩ := g.complete r hr fixed
  have de := canonical (h.live.red d hd) (g.live.red e he) fun f =>
    (eq f).trans (same f).symm
  exact de.symm ▸ he

theorem Reachable.same_width (h : Reachable roots vars ds xs) (g : Reachable roots vars es xs) :
    ds.length = es.length :=
  Nat.le_antisymm (size_le h.live.nd (h.subset g)) (size_le g.live.nd (g.subset h))

private theorem cost_congr (nd : ds.Nodup) (ne : es.Nodup)
    (eq : ∀ d, d ∈ ds ↔ d ∈ es) (ys : List Var) :
    problem.cost ds ys = problem.cost es ys := by
  induction ys generalizing ds es with
  | nil => rfl
  | cons x ys ih =>
    have same (d) : d ∈ ds.filter (active x) ↔ d ∈ es.filter (active x) := by
      simp only [List.mem_filter,eq]
    have len := Nat.le_antisymm (size_le (nd.filter (active x)) fun d => (same d).mp)
      (size_le (ne.filter _) fun d => (same d).mpr)
    have next (d) : d ∈ advance ds x ↔ d ∈ advance es x := by
      simp only [advance,List.mem_eraseDups,List.mem_flatMap,eq]
    simp only [Problem.cost,problem_step,len]
    exact congrArg (_ + ·) (ih (unique_list _) (unique_list _) next)

theorem Reachable.same_cost (h : Reachable roots vars ds xs) (g : Reachable roots vars es xs)
    (ys : List Var) : problem.cost ds ys = problem.cost es ys :=
  cost_congr h.live.nd g.live.nd (fun _ => ⟨fun hd => h.subset g hd,fun he => g.subset h he⟩) ys

#print axioms Reachable.step
#print axioms Reachable.same_cost
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP
