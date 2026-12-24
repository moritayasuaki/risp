import HandlerSCTBarrierChain

/-!
In a forest with the conjunction of all tests and one distinguished
singleton, the singleton saves exactly one node if it comes last.
This calculation uses the optimizer's own cofactor charge.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SinglePair
open Barrier (atom chain atom_dep chain_true chain_reduced)

variable {ds : List BDD} {d : BDD} {p v : Var} {xs : List Var}

private theorem atom_red (v : Var) : Reduced (atom v) := chain_reduced _ (by simp)

private theorem atom_eval (p : Var) (f : Var → Bool) : eval (atom p) f = f p := by
  simp [atom,chain_true,chain.eq_1,eval]

private theorem chain_eval (xs : List Var) (f : Var → Bool) :
    eval (chain true xs) f = xs.all f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [chain_true,eval,ih]

private theorem separate (sem : ∀ f, eval d f = xs.all f)
    (u : Var) (m : u ∈ xs) (ne : u ≠ p) : d ≠ atom p := by
  intro same
  have e := sem (fun w => decide (w = p))
  rw [same,atom_eval,decide_eq_true (rfl : p = p)] at e
  exact ne (of_decide_eq_true (List.all_eq_true.mp e.symm u m))

/-- In addition to the residual conjunction, only the distinguished
singleton (until tested) and terminals can survive. -/
private structure State (ds : List BDD) (d : BDD) (xs : List Var) (p : Var) : Prop where
  nd : ds.Nodup
  red : ∀ e ∈ ds, Reduced e
  full : d ∈ ds
  sem : ∀ f, eval d f = xs.all f
  single : p ∈ xs → atom p ∈ ds
  only : ∀ e ∈ ds, e = d ∨ (e = atom p ∧ p ∈ xs) ∨ ∃ b, e = .leaf b

private theorem split (s : State ds d (v::xs) p) (fresh : v ∉ xs)
    (f : Var → Bool) (b : Bool) : eval (cofactor v b d) f = (b && xs.all f) := by
  rw [cofactor_eval _ _ (s.red d s.full),s.sem,List.all_cons]
  have eq : xs.all (assign f v b) = xs.all f := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    exact ⟨fun h x m => by simpa [assign,show x ≠ v by rintro rfl; contradiction] using h x m,
      fun h x m => by simpa [assign,show x ≠ v by rintro rfl; contradiction] using h x m⟩
  simp [eq,assign]

private theorem atom_copy (ne : p ≠ v) (b : Bool) : cofactor v b (atom p) = atom p := by
  apply canonical (cofactor_reduced _ _ (atom_red p)) (atom_red p)
  intro f
  simp [cofactor_eval _ _ (atom_red p),atom_eval,assign,ne]

private theorem next (s : State ds d (v::xs) p) (fresh : v ∉ xs) :
    State (advance ds v) (cofactor v true d) xs p := by
  refine ⟨unique_list _,?_,(mem_advance s.red).mpr ⟨_,s.full,true,rfl⟩,
    fun f => by simpa using split s fresh f true,?_,?_⟩
  · intro e m
    obtain ⟨a,ma,b,rfl⟩ := (mem_advance s.red).mp m
    exact cofactor_reduced _ _ (s.red a ma)
  · intro m
    have ne : p ≠ v := by rintro rfl; contradiction
    exact (mem_advance s.red).mpr ⟨_,s.single (List.mem_cons_of_mem _ m),true,(atom_copy ne _).symm⟩
  intro e m
  obtain ⟨a,ma,b,rfl⟩ := (mem_advance s.red).mp m
  have red := cofactor_reduced v b (s.red a ma)
  rcases s.only a ma with rfl|⟨rfl,h⟩|⟨c,rfl⟩
  · cases b
    · exact .inr (.inr ⟨false,canonical red trivial (fun f => split s fresh f false)⟩)
    · exact .inl rfl
  · by_cases eq : p = v
    · subst p
      exact .inr (.inr ⟨b,canonical red trivial fun f => by
        simp [cofactor_eval _ _ (atom_red v),atom_eval,assign,eval]⟩)
    exact .inr (.inl ⟨atom_copy eq _,(List.mem_cons.mp h).resolve_left eq⟩)
  · exact .inr (.inr ⟨c,canonical red trivial fun f => cofactor_eval _ _ (s.red _ ma) f⟩)

private theorem charge (s : State ds d (v::xs) p) (fresh : v ∉ xs) :
    (ds.filter (active v)).length = if p = v ∧ xs ≠ [] then 2 else 1 := by
  have on : active v d = true := by
    apply decide_eq_true
    intro e
    have eq := congrArg (fun a => eval a (fun _ => true)) e
    simp [split s fresh] at eq
  have mem := List.mem_filter.mpr ⟨s.full,on⟩
  have only (e) (m : e ∈ ds.filter (active v)) : e = d ∨ (e = atom p ∧ v = p) := by
    obtain ⟨he,act⟩ := List.mem_filter.mp m
    have dep := (depends_iff (s.red _ he) v).mpr (of_decide_eq_true act)
    rcases s.only _ he with rfl|⟨rfl,_⟩|⟨b,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨rfl,(atom_dep _ _).mp dep⟩
    · simp [Depends,eval] at dep
  have nd := s.nd.filter (active v)
  split
  · rename_i h
    obtain ⟨rfl,nonempty⟩ := h
    obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil xs nonempty
    have ne := separate s.sem u (List.mem_cons_of_mem _ m)
      (show u ≠ p by rintro rfl; contradiction)
    have activeAtom : active p (atom p) = true :=
      decide_eq_true ((depends_iff (atom_red p) p).mp ((atom_dep p p).mpr rfl))
    have am := List.mem_filter.mpr ⟨s.single List.mem_cons_self,activeAtom⟩
    change _ = [d,atom p].length
    apply Nat.le_antisymm
    · apply size_le nd
      intro e m
      simpa using only e m
    · apply size_le (show [d,atom p].Nodup by simp [ne])
      simp [List.cons_subset,mem,am]
  · rename_i h
    change _ = [d].length
    apply Nat.le_antisymm
    · apply size_le nd
      intro e m
      rw [List.mem_singleton]
      rcases only e m with rfl|⟨rfl,rfl⟩
      · rfl
      have nil : xs = [] := by simp_all
      subst xs
      exact canonical (atom_red _) (s.red _ s.full) fun f => by simp [atom_eval,s.sem]
    · exact List.length_pos_of_mem mem

private theorem price (s : State ds d xs p) (nd : xs.Nodup) :
    problem.cost ds xs =
      xs.length + (if p ∈ xs ∧ xs.getLast? ≠ some p then 1 else 0) := by
  induction xs generalizing ds d with
  | nil => simp [Problem.cost]
  | cons v xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    simp only [Problem.cost,problem_step,charge s fresh,ih (next s fresh) rest,List.length_cons]
    cases xs with
    | nil => simp; exact Eq.symm
    | cons u us =>
      simp only [List.getLast?_cons_cons,show p ∈ v::u::us ↔ p=v ∨ p ∈ u::us from List.mem_cons]
      by_cases eq : p = v
      · subst p
        have ne : (u::us).getLast? ≠ some v := by
          rw [List.getLast?_eq_some_getLast (by simp)]
          intro h
          exact fresh ((Option.some.inj h) ▸ List.getLast_mem (show u::us ≠ [] by simp))
        simp only [ne,ne_eq,not_false_eq_true,true_or,and_self,if_true,
          List.cons_ne_nil,fresh,false_and,if_false]
        omega
      · simp only [eq,false_or,false_and,if_false]
        omega

/-- Input storage order xs and candidate order ys need not agree. -/
theorem pair_price {xs ys : List Var} (sorted : xs.Pairwise Before) (perm : ys.Perm xs)
    (m : p ∈ xs) (large : 2 ≤ xs.length) :
    problem.cost [chain true xs,atom p] ys =
      ys.length + 1 - (if ys.getLast? = some p then 1 else 0) := by
  have nd : xs.Nodup := sorted.imp (fun lt eq => by subst_vars; exact lt.asymm lt)
  have diff : ∃ u ∈ xs, u ≠ p := by
    apply Classical.byContradiction
    intro no
    have sub : xs ⊆ [p] := fun u h => List.mem_singleton.mpr
      (Classical.byContradiction fun ne => no ⟨u,h,ne⟩)
    have := size_le nd sub
    simp at this
    omega
  obtain ⟨u,hu,ne⟩ := diff
  have distinct := separate (chain_eval xs) u hu ne
  have s : State [chain true xs,atom p] (chain true xs) ys p := by
    refine ⟨by simp [distinct],?_,List.mem_cons_self,
      fun f => (chain_eval _ _).trans perm.all_eq.symm,fun _ => by simp,?_⟩
    · intro e h
      rcases List.mem_cons.mp h with rfl|h
      · exact chain_reduced true sorted
      obtain rfl := List.mem_singleton.mp h
      exact atom_red p
    intro e h
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl rfl
    exact .inr (.inl ⟨List.mem_singleton.mp h,perm.symm.subset m⟩)
  rw [price s (nd.perm perm.symm)]
  have mem := perm.symm.subset m
  by_cases eq : ys.getLast? = some p <;> simp [eq,mem]

#print axioms pair_price
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SinglePair
