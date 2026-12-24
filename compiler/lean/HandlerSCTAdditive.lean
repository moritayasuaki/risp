import HandlerSCTProjection

/-!
Each live test costs at least one decision. Charge the excess at the
tests of a block to its projection. Each block can use an independent
assignment to the other tests. Even with interleaved blocks, a charge
appears at most once per block containing its test.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Additive

def project (ds : List BDD) (xs block : List Var) (b : Bool) : List BDD :=
  Projection.project ds (xs.filter fun v => !block.contains v) b

variable {ds es : List BDD} {xs ys drop : List Var} {b : Bool}

theorem subset (h : Live ds xs) (block : List Var) (b : Bool) :
    support (project ds xs block b) ⊆ block := by
  intro v hv
  have source := Projection.subset h (xs.filter fun w => !block.contains w) b hv
  have out := Projection.outside h (xs.filter fun w => !block.contains w) b hv
  simpa [source] using out

theorem perm (h : Live ds xs) (p : ys.Perm xs) (block : List Var) (b : Bool) :
    let zs := support (project ds xs block b)
    (ys.filter zs.contains).Perm zs :=
  Projection.perm h (xs.filter fun w => !block.contains w) b ys p

/-- Fix tests outside the block in two stages, with true for the
listed tests and false for their complement. -/
def mask (xs block ones : List Var) :=
  xs.filter fun v => !block.contains v && ones.contains v

def zeros (xs block ones : List Var) :=
  xs.filter fun v => !block.contains v && !ones.contains v

def signed (ds : List BDD) (xs block ones : List Var) :=
  Projection.project (Projection.project ds (mask xs block ones) true)
    (zeros xs block ones) false

theorem signed_live (h : Live ds xs) (block ones : List Var) :
    Live (signed ds xs block ones) (support (signed ds xs block ones)) :=
  Projection.live (Projection.live h (mask xs block ones) true) (zeros xs block ones) false

theorem signed_length (ds : List BDD) (xs block ones : List Var) :
    (signed ds xs block ones).length ≤ ds.length :=
  Nat.le_trans (Projection.length_le ..) (Projection.length_le ds (mask xs block ones) true)

/-- A second restriction still leaves each root no larger than its
original source. The bound is linear in the number of input roots. -/
theorem signed_size (h : Live ds xs) (block ones : List Var) :
    count (signed ds xs block ones) ≤ ds.length * count ds := by
  refine Nat.le_trans (Space.forest_size ?_)
    (Nat.mul_le_mul_right _ (signed_length ds xs block ones))
  intro e he
  obtain ⟨f,hf,rfl⟩ := Projection.origin he
  obtain ⟨d,hd,rfl⟩ := Projection.origin hf
  have red : ∀ x ∈ [d], Reduced x := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.red _ hd
  have live : Live [d] (support [d]) :=
    ⟨by simp,red,support_nodup _,support_iff red⟩
  have first := Projection.size live (mask xs block ones) true
  have second := Projection.size (Projection.live live (mask xs block ones) true)
    (zeros xs block ones) false
  have len : (Projection.project [d] (mask xs block ones) true).length = 1 := rfl
  rw [len,Nat.one_mul] at second
  rw [List.length_singleton,Nat.one_mul] at first
  exact Nat.le_trans second (Nat.le_trans first (Space.size_mono hd))

theorem signed_subset (h : Live ds xs) (block ones : List Var) :
    support (signed ds xs block ones) ⊆ block := by
  intro v hv
  have first := Projection.live h (mask xs block ones) true
  have seen := Projection.subset first (zeros xs block ones) false hv
  have mem := Projection.subset h (mask xs block ones) true seen
  have h₁ := Projection.outside h (mask xs block ones) true seen
  have h₂ := Projection.outside first (zeros xs block ones) false hv
  by_cases one : v ∈ ones
  · simpa [mask,mem,one] using h₁
  · simpa [zeros,mem,one] using h₂

private theorem filters (h : Live ds xs) (ys block ones : List Var) :
    let es := Projection.project ds (mask xs block ones) true
    let zs := support (signed ds xs block ones)
    (ys.filter (support es).contains).filter zs.contains = ys.filter zs.contains := by
  intro es zs
  have sub : zs ⊆ support es :=
    Projection.subset (Projection.live h (mask xs block ones) true) (zeros xs block ones) false
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  by_cases active : v ∈ zs
  · simp [active,sub active]
  · simp [active]

theorem signed_perm (h : Live ds xs) (p : ys.Perm xs) (block ones : List Var) :
    let zs := support (signed ds xs block ones)
    (ys.filter zs.contains).Perm zs := by
  intro zs
  rw [← filters h ys block ones]
  exact Projection.perm (Projection.live h (mask xs block ones) true)
    (zeros xs block ones) false _ (Projection.perm h (mask xs block ones) true _ p)

/-- Excess decisions charged by the original order on a set of tests. -/
private def excess (block : List Var) (ds : List BDD) : List Var → Nat
  | [] => 0
  | v :: vs =>
    (if v ∈ block then (ds.filter (active v)).length - 1 else 0) +
      excess block (advance ds v) vs

/-- Each retained level pays no more in the projection. A skipped
level contributes no projected cost, even if it belongs to the block. -/
private theorem simulate (h : Live ds xs) (block : List Var) (keep : Var → Bool)
    (he : Live es (xs.filter keep)) (inside : ∀ v, keep v = true → v ∈ block)
    (untouched : ∀ v, keep v = true → v ∉ drop) (rel : Projection.Related ds es drop b) :
    problem.cost es (xs.filter keep) ≤ (xs.filter keep).length + excess block ds xs := by
  induction xs generalizing ds es with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    cases on : keep v with
    | false =>
      have gone : v ∉ (v :: vs).filter keep :=
        fun hv => Bool.noConfusion ((List.mem_filter.mp hv).2.symm.trans on)
      have next := Projection.skip h.red he rel gone
      rw [List.filter_cons_of_neg (by simp [on])] at he ⊢
      have tail := ih h.step he next
      rw [excess]
      omega
    | true =>
      rw [List.filter_cons_of_pos on] at he ⊢
      have next := Projection.step h.red he.red rel (untouched v on)
      have tail := ih h.step he.step next
      have le := Projection.charge h.red he.nd rel v
      simp only [Problem.cost,problem_step,List.length_cons,excess,if_pos (inside v on)]
      omega

private theorem one (h : Live ds xs) (p : ys.Perm xs) (block : List Var) (b : Bool) :
    let es := project ds xs block b
    problem.cost es (ys.filter (support es).contains) - (support es).length ≤
      excess block ds ys := by
  intro es
  let mask := xs.filter fun w => !block.contains w
  have order := perm h p block b
  have le := simulate (h.perm p) block (support es).contains
    ((Projection.live h mask b).perm order)
    (fun _ mem => subset h block b (List.contains_iff_mem.mp mem))
    (fun _ mem => Projection.outside h mask b (List.contains_iff_mem.mp mem))
    (fun _ mem => Projection.origin mem)
  rw [order.length_eq,Nat.add_comm] at le
  exact Nat.sub_le_iff_le_add.mpr le

/-- A projection cannot increase the excess on any subset of tests.
This allows another projection with a different truth value. -/
private theorem monotone (h : Live ds xs) (block : List Var) (keep : Var → Bool)
    (he : Live es (xs.filter keep)) (untouched : ∀ v, keep v = true → v ∉ drop)
    (rel : Projection.Related ds es drop b) :
    excess block es (xs.filter keep) ≤ excess block ds xs := by
  induction xs generalizing ds es with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    cases on : keep v with
    | false =>
      have gone : v ∉ (v :: vs).filter keep :=
        fun hv => Bool.noConfusion ((List.mem_filter.mp hv).2.symm.trans on)
      have next := Projection.skip h.red he rel gone
      rw [List.filter_cons_of_neg (by simp [on])] at he ⊢
      exact Nat.le_trans (ih h.step he next) (Nat.le_add_left ..)
    | true =>
      rw [List.filter_cons_of_pos on] at he ⊢
      have next := Projection.step h.red he.red rel (untouched v on)
      have le := Projection.charge h.red he.nd rel v
      rw [excess,excess]
      exact Nat.add_le_add (by split <;> omega) (ih h.step he.step next)

private theorem signed_one (h : Live ds xs) (p : ys.Perm xs) (block ones : List Var) :
    let es := signed ds xs block ones
    problem.cost es (ys.filter (support es).contains) - (support es).length ≤
      excess block ds ys := by
  intro es
  let ds' := Projection.project ds (mask xs block ones) true
  let ys' := ys.filter (support ds').contains
  have first := Projection.live h (mask xs block ones) true
  have p₁ := Projection.perm h (mask xs block ones) true ys p
  have p₂ := Projection.perm first (zeros xs block ones) false ys' p₁
  have a := monotone (h.perm p) block (support ds').contains (first.perm p₁)
    (fun _ mem => Projection.outside h (mask xs block ones) true (List.contains_iff_mem.mp mem))
    (fun _ mem => Projection.origin mem)
  have le := simulate (first.perm p₁) block (support es).contains
    ((signed_live h block ones).perm p₂)
    (fun _ mem => signed_subset h block ones (List.contains_iff_mem.mp mem))
    (fun _ mem => Projection.outside first (zeros xs block ones) false (List.contains_iff_mem.mp mem))
    (fun _ mem => Projection.origin mem)
  change problem.cost es (ys'.filter (support es).contains) ≤
    (ys'.filter (support es).contains).length + excess block ds' ys' at le
  have len : (ys'.filter (support es).contains).length = (support es).length := p₂.length_eq
  have eq : ys'.filter (support es).contains = ys.filter (support es).contains :=
    filters h ys block ones
  rw [len,Nat.add_comm,eq] at le
  exact Nat.le_trans (Nat.sub_le_iff_le_add.mpr le) a

variable {α : Type}

private def total (ds : List BDD) (ys : List Var) (gs : List (List Var × α)) :=
  (gs.map fun g => excess g.1 ds ys).sum

private theorem total_step (ds : List BDD) (v : Var) (vs : List Var)
    (gs : List (List Var × α)) :
    total ds (v :: vs) gs = gs.countP (fun g => g.1.contains v) *
      ((ds.filter (active v)).length - 1) + total (advance ds v) vs gs := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    unfold total at ih ⊢
    rw [List.map_cons,List.sum_cons,excess,ih,List.countP_cons,List.map_cons,List.sum_cons]
    by_cases mem : v ∈ g.1 <;> simp [mem,Nat.succ_mul] <;> omega

private theorem budget (h : Live ds xs) (gs : List (List Var × α)) (k : Nat)
    (bounded : ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ k) :
    k * xs.length + total ds xs gs ≤ k * problem.cost ds xs := by
  induction xs generalizing ds with
  | nil =>
    rw [List.length_nil,Problem.cost,Nat.mul_zero,Nat.zero_add]
    clear bounded h
    induction gs with
    | nil => exact Nat.le_refl _
    | cons g gs ih => simpa [total,excess] using ih
  | cons v vs ih =>
    obtain ⟨d,hd,dep⟩ := (h.support v).mp List.mem_cons_self
    have on : active v d = true := decide_eq_true ((depends_iff (h.red d hd) v).mp dep)
    have pos : 0 < (ds.filter (active v)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hd,on⟩)
    have paid := Nat.mul_le_mul_right ((ds.filter (active v)).length - 1)
      (bounded v List.mem_cons_self)
    have inc : k * ((ds.filter (active v)).length - 1) + k =
        k * (ds.filter (active v)).length := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_one_add_one_eq_of_pos pos]
    have tail := ih h.step (fun w mem => bounded w (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,total_step,Problem.cost,problem_step,Nat.mul_succ,Nat.mul_add]
    omega

private theorem combine (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × α))
    (k : Nat) (bounded : ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ k)
    (value : List Var × α → Nat) (small : ∀ g, value g ≤ excess g.1 ds ys) :
    k * xs.length + (gs.map value).sum ≤ k * problem.cost ds ys := by
  have le := budget (h.perm p) gs k (fun v mem => bounded v (p.subset mem))
  rw [p.length_eq] at le
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) le
  clear le bounded
  unfold total
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (small g) ih

private theorem round {n k x c : Nat} (size : n ≤ c) (pos : 0 < k) (le : k*n + x ≤ k*c) :
    n + (x+k-1)/k ≤ c := by
  rw [Nat.add_comm]
  apply (Nat.le_sub_iff_add_le size).mp
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.mul_comm _ k,Nat.mul_sub]
  omega

private theorem once (gs : List (List Var × α)) (nd : (gs.map Prod.fst).flatten.Nodup) (v : Var) :
    gs.countP (fun g => g.1.contains v) ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.flatten_cons] at nd
    have n := List.nodup_append.mp nd
    rw [List.countP_cons]
    by_cases head : v ∈ g.1
    · have absent : gs.filter (fun b => b.1.contains v) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb mem
        have there : v ∈ (gs.map Prod.fst).flatten := List.mem_flatten.mpr
          ⟨b.1,List.mem_map.mpr ⟨b,hb,rfl⟩,List.contains_iff_mem.mp mem⟩
        exact n.2.2 v head v there rfl
      rw [List.countP_eq_length_filter,absent]
      simp [head]
    · simpa [head] using ih n.2.1

/-- Blocks may overlap or repeat. A test contributes excess decisions
once for each block containing it, regardless of duplicates within the
block. No single order needs to minimize all projections at once. -/
theorem lower_overlap (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × Bool))
    (k : Nat) (bounded : ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ k) :
    k * xs.length + (gs.map fun g => let es := project ds xs g.1 g.2
      problem.cost es (ys.filter (support es).contains) - (support es).length).sum ≤
      k * problem.cost ds ys := by
  refine combine h p gs k bounded _ ?_
  exact fun g => one h p g.1 g.2

theorem lower_ceil (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × Bool))
    (k : Nat) (bounded : ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ k) (pos : 0 < k) :
    xs.length + ((gs.map fun g => let es := project ds xs g.1 g.2
      problem.cost es (ys.filter (support es).contains) - (support es).length).sum + k - 1) / k ≤
      problem.cost ds ys := by
  exact round (by rw [← p.length_eq]; exact (h.perm p).lower) pos (lower_overlap h p gs k bounded)

/-- Any disjoint collection of blocks contributes an additive lower
bound. Blocks need not exhaust the support, and the tested order can
interleave their variables arbitrarily. -/
theorem lower (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × Bool))
    (nd : (gs.map Prod.fst).flatten.Nodup) :
    xs.length + (gs.map fun g => let es := project ds xs g.1 g.2
      problem.cost es (ys.filter (support es).contains) - (support es).length).sum ≤
      problem.cost ds ys := by
  simpa only [Nat.one_mul] using lower_overlap h p gs 1 (fun v _ => once gs nd v)

/-- Each block can use its own assignment to all outside tests. -/
theorem signed_overlap (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × List Var))
    (k : Nat) (bounded : ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ k) :
    k * xs.length + (gs.map fun g => let es := signed ds xs g.1 g.2
      problem.cost es (ys.filter (support es).contains) - (support es).length).sum ≤
      k * problem.cost ds ys := by
  refine combine h p gs k bounded _ ?_
  exact fun g => signed_one h p g.1 g.2

theorem signed_ceil (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × List Var))
    (k : Nat) (bounded : ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ k) (pos : 0 < k) :
    xs.length + ((gs.map fun g => let es := signed ds xs g.1 g.2
      problem.cost es (ys.filter (support es).contains) - (support es).length).sum + k - 1) / k ≤
      problem.cost ds ys := by
  exact round (by rw [← p.length_eq]; exact (h.perm p).lower) pos (signed_overlap h p gs k bounded)

theorem signed_lower (h : Live ds xs) (p : ys.Perm xs) (gs : List (List Var × List Var))
    (nd : (gs.map Prod.fst).flatten.Nodup) :
    xs.length + (gs.map fun g => let es := signed ds xs g.1 g.2
      problem.cost es (ys.filter (support es).contains) - (support es).length).sum ≤
      problem.cost ds ys := by
  simpa only [Nat.one_mul] using signed_overlap h p gs 1 (fun v _ => once gs nd v)

#print axioms subset
#print axioms perm
#print axioms lower
#print axioms lower_overlap
#print axioms lower_ceil
#print axioms signed_live
#print axioms signed_length
#print axioms signed_size
#print axioms signed_subset
#print axioms signed_perm
#print axioms signed_lower
#print axioms signed_overlap
#print axioms signed_ceil
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Additive
