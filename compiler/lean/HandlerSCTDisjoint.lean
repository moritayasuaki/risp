import HandlerSCTProjection
import HandlerSCTPrefix
import HandlerSCTMatching

/-!
A two-test restriction needing at least three decisions forces at
least one of its tests to have a second decision in the full order.
In each clique all but one test must therefore pay an extra decision.
Place each clique consecutively and certify the result only when it
attains the lower bound.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Disjoint

/-- Only solve two-test problems. Requiring both tests to survive
avoids claiming costs on tests outside the restriction. -/
def witness (ds : List BDD) (xs : List Var) (u v : Var) (b : Bool) : Bool :=
  let es := Projection.project ds ((xs.erase u).erase v) b
  if support es == [u,v] then decide (2 < (problem.solve es [u,v]).cost) else false

def paired (ds : List BDD) (xs : List Var) (u v : Var) :=
  witness ds xs u v false || witness ds xs u v true

/-- Process the tests from right to left. A test joins the first
clique in which it conflicts with every member. Failed comparisons
continue on the remaining cliques only. -/
def place (link : Var → Var → Bool) (u : Var) :
    List (List Var) → List (List Var)
  | [] => [[u]]
  | g :: gs =>
    if g.all (link u) then (u :: g) :: gs
    else g :: place link u gs

def groups (link : Var → Var → Bool) : List Var → List (List Var)
  | [] => []
  | u :: us => place link u (groups link us)

structure Plan where
  order : List Var
  bonus : Nat
  deriving Repr

def plan (link : Var → Var → Bool) (xs : List Var) : Plan :=
  let gs := groups link xs
  ⟨gs.flatten,xs.length - gs.length⟩

def tryPlan (ds : List BDD) (xs : List Var) (link : Var → Var → Bool) : Option Space.Result :=
    let m := count ds
    let a := plan link xs
    let lo := xs.length + a.bonus
    if lo = m then some ⟨xs,m,0,0⟩
    else if a.bonus > 0 ∧ Sparse.capped ds a.order m = lo then some ⟨a.order,lo,0,0⟩
    else none

def solve (ds : List BDD) (xs : List Var) : Option Space.Result :=
  if 2 * xs.length < count ds ∧ 1 < (Matching.decisions ds).length then none
  else tryPlan ds xs (paired ds xs)

variable {link : Var → Var → Bool} {ds es : List BDD} {xs ys drop : List Var} {u v : Var} {b : Bool}

/-- Proof only. Record each level charged for more than one decision. -/
def extra (ds : List BDD) : List Var → List Var
  | [] => []
  | v :: vs =>
    let tail := extra (advance ds v) vs
    if 1 < (ds.filter (active v)).length then v :: tail else tail

theorem extra_le (h : Live ds xs) :
    xs.length + (extra ds xs).length ≤ problem.cost ds xs := by
  induction xs generalizing ds with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    obtain ⟨d,hd,dep⟩ := (h.support v).mp List.mem_cons_self
    have on : active v d = true := decide_eq_true ((depends_iff (h.red d hd) v).mp dep)
    have pos : 0 < (ds.filter (active v)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hd,on⟩)
    have tail := ih h.step
    simp only [extra,Problem.cost,problem_step,List.length_cons]
    split
    · rw [List.length_cons]; omega
    · omega

/-- If no retained test was expensive in the full order, the
restriction cannot cost more than one decision per retained test. -/
private theorem cheap (h : Live ds xs) (keep : Var → Bool)
    (he : Live es (xs.filter keep)) (untouched : ∀ v, keep v = true → v ∉ drop)
    (rel : Projection.Related ds es drop b)
    (free : ∀ v, keep v = true → v ∉ extra ds xs) :
    problem.cost es (xs.filter keep) ≤ (xs.filter keep).length := by
  induction xs generalizing ds es with
  | nil => exact Nat.le_refl _
  | cons v xs ih =>
    have tail : ∀ w, keep w = true → w ∉ extra (advance ds v) xs := by
      intro w kw mem
      apply free w kw
      simp only [extra]
      split
      · exact List.mem_cons_of_mem _ mem
      · exact mem
    cases on : keep v with
    | false =>
      have gone : v ∉ (v :: xs).filter keep :=
        fun hv => Bool.noConfusion ((List.mem_filter.mp hv).2.symm.trans on)
      have next := Projection.skip h.red he rel gone
      rw [List.filter_cons_of_neg (by simp [on])] at he ⊢
      exact ih h.step he next tail
    | true =>
      rw [List.filter_cons_of_pos on] at he ⊢
      have next := Projection.step h.red he.red rel (untouched v on)
      have rest := ih h.step he.step next tail
      have le := Projection.charge h.red he.nd rel v
      have small : (ds.filter (active v)).length ≤ 1 := by
        apply Nat.le_of_not_gt
        intro high
        exact free v on (by simp [extra,high])
      simp only [List.length_cons,Problem.cost,problem_step]
      omega

theorem hit (h : Live ds xs) (p : ys.Perm xs) (found : witness ds xs u v b = true) :
    u ∈ extra ds ys ∨ v ∈ extra ds ys := by
  let mask := (xs.erase u).erase v
  let sub := Projection.project ds mask b
  have live := Projection.live h mask b
  have order := Projection.perm h mask b ys p
  let keep := fun w => (support sub).contains w
  have protect : ∀ w, keep w = true → w ∉ mask :=
    fun _ mem => Projection.outside h mask b (List.contains_iff_mem.mp mem)
  have related : Projection.Related ds sub mask b := fun _ mem => Projection.origin mem
  change (if support sub == [u,v] then decide (2 < (problem.solve sub [u,v]).cost)
    else false) = true at found
  split at found
  · rename_i eq
    have two : support sub = [u,v] := eq_of_beq eq
    have high := of_decide_eq_true found
    rw [← two] at high
    have min := (live_optimal live).2.2 _ order
    apply Classical.byContradiction
    intro absent
    have free : ∀ w, keep w = true → w ∉ extra ds ys := by
      intro w mem paid
      have hw := List.contains_iff_mem.mp mem
      change w ∈ support sub at hw
      rw [two] at hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact absent (.inl paid)
      · exact absent (.inr paid)
    have small := cheap (h.perm p) keep (live.perm order) protect related free
    have le := Nat.le_trans min small
    rw [order.length_eq] at le
    have size : (support sub).length = 2 := by rw [two]; rfl
    exact Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_of_eq size)) high
  · contradiction

def Valid (link : Var → Var → Bool) (gs : List (List Var)) : Prop :=
  ∀ g ∈ gs, g.Pairwise fun u v => link u v = true

theorem place_spec {gs : List (List Var)} (ok : Valid link gs) (u : Var) :
    let next := place link u gs
    next.flatten.Perm (u :: gs.flatten) ∧ Valid link next := by
  induction gs with
  | nil =>
    refine ⟨.rfl,?_⟩
    simp [Valid,place]
  | cons g gs ih =>
    have head := ok _ List.mem_cons_self
    have tail : Valid link gs := fun _ mem => ok _ (List.mem_cons_of_mem _ mem)
    simp only [place,List.flatten_cons]
    split
    · rename_i yes
      refine ⟨.rfl,?_⟩
      intro l mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp yes,head⟩
      · exact tail _ later
    · obtain ⟨perm,good⟩ := ih tail
      refine ⟨(perm.append_left g).trans List.perm_middle,?_⟩
      intro l mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact head
      · exact good _ later

theorem groups_spec (link : Var → Var → Bool) (us : List Var) :
    let gs := groups link us
    gs.flatten.Perm us ∧ Valid link gs := by
  induction us with
  | nil => exact ⟨.rfl,by simp [Valid,groups]⟩
  | cons u us ih =>
    obtain ⟨perm,good⟩ := place_spec ih.2 u
    exact ⟨perm.trans (ih.1.cons u),good⟩

/-- Every pair in one clique needs an extra decision on at least one
endpoint. Therefore at most one test in each clique can be cheap. -/
theorem clique_bound
    (forces : ∀ u v, link u v = true → u ∈ extra ds ys ∨ v ∈ extra ds ys) (g : List Var)
    (ok : g.Pairwise fun u v => link u v = true) :
    (g.filter fun w => !(extra ds ys).contains w).length ≤ 1 := by
  let cheap := fun w => !(extra ds ys).contains w
  have connected := ok.filter cheap
  cases eq : g.filter cheap with
  | nil => exact Nat.zero_le _
  | cons u us =>
    cases us with
    | nil => exact Nat.le_refl _
    | cons v vs =>
      rw [eq] at connected
      have pair := (List.pairwise_cons.mp connected).1 v List.mem_cons_self
      have pay := forces u v pair
      have never (w : Var) (mem : w ∈ u :: v :: vs) : w ∉ extra ds ys := by
        rw [← eq] at mem
        simpa [cheap] using (List.mem_filter.mp mem).2
      exact False.elim (pay.elim (never _ List.mem_cons_self)
        (never _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem groups_bound
    (forces : ∀ u v, link u v = true → u ∈ extra ds ys ∨ v ∈ extra ds ys) (gs : List (List Var))
    (ok : Valid link gs) :
    (gs.flatten.filter fun w => !(extra ds ys).contains w).length ≤ gs.length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have a := clique_bound forces g (ok _ List.mem_cons_self)
    have b := ih fun _ mem => ok _ (List.mem_cons_of_mem _ mem)
    rw [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
    omega

theorem lower_of (h : Live ds xs) (p : ys.Perm xs) (link : Var → Var → Bool)
    (forces : ∀ u v, link u v = true → u ∈ extra ds ys ∨ v ∈ extra ds ys) :
    xs.length + (plan link xs).bonus ≤ problem.cost ds ys := by
  obtain ⟨perm,good⟩ := groups_spec link xs
  have few := groups_bound forces _ good
  rw [(perm.filter _).length_eq] at few
  have paid : (xs.filter (extra ds ys).contains).length ≤ (extra ds ys).length := by
    apply size_le (h.once.filter _)
    exact fun _ mem => List.contains_iff_mem.mp (List.mem_filter.mp mem).2
  have count := (List.filter_append_perm (extra ds ys).contains xs).length_eq
  rw [List.length_append] at count
  have price := extra_le (h.perm p)
  rw [p.length_eq] at price
  simp only [plan]
  omega

theorem optimal_of (h : Live ds xs) (sorted : xs.Pairwise Before) (link : Var → Var → Bool)
    (forces : ∀ ys, ys.Perm xs → ∀ u v, link u v = true → u ∈ extra ds ys ∨ v ∈ extra ds ys)
    {a : Space.Result} (found : tryPlan ds xs link = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  have base := baseline h sorted
  have lower (ys : List Var) (p : ys.Perm xs) := lower_of h p link (forces ys p)
  have bound := lower xs .rfl
  simp only [tryPlan] at found
  split at found
  · rename_i eq
    cases found
    exact ⟨.rfl,base.symm,fun _ p => eq ▸ lower _ p,rfl,rfl⟩
  split at found
  · rename_i win
    cases found
    have eq := win.2
    rw [Sparse.capped_eq] at eq
    have perm := (groups_spec link xs).1
    exact ⟨perm,by simp only; omega,fun _ p => lower _ p,rfl,rfl⟩
  · contradiction

theorem forced (h : Live ds xs) (ys : List Var) (p : ys.Perm xs) (u v : Var)
    (test : paired ds xs u v = true) : u ∈ extra ds ys ∨ v ∈ extra ds ys := by
  rw [paired,Bool.or_eq_true_iff] at test
  exact test.elim (fun m => hit h p m) (fun m => hit h p m)

theorem lower (h : Live ds xs) (p : ys.Perm xs) :
    xs.length + (plan (paired ds xs) xs).bonus ≤ problem.cost ds ys :=
  lower_of h p _ (forced h _ p)

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (found : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  simp only [solve] at found
  split at found
  · contradiction
  exact optimal_of h sorted _ (forced h) found

/-- Each place operation compares the incoming test with each
previously placed test at most once. Budget both truth values even
when the first one succeeds. -/
def probes (link : Var → Var → Bool) : List Var → Nat
  | [] => 0
  | _ :: us => 2 * (groups link us).flatten.length + probes link us

theorem probe_bound (link : Var → Var → Bool) (us : List Var) :
    probes link us + us.length = us.length * us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [probes,(groups_spec link us).1.length_eq,List.length_cons,Nat.mul_succ,
      Nat.succ_mul us.length]
    omega

/-- At most n(n−1) projections. Each keeps at most r roots and rM
distinct nodes. A two-test solver never splits a third level. -/
theorem resources (h : Live ds xs) :
    let a := plan (paired ds xs) xs
    a.order.length = xs.length ∧ a.bonus ≤ xs.length ∧
    probes (paired ds xs) xs ≤ xs.length * (xs.length - 1) ∧
    ∀ u v b, let es := Projection.project ds ((xs.erase u).erase v) b
      es.length ≤ ds.length ∧ count es ≤ ds.length * count ds := by
  refine ⟨(groups_spec (paired ds xs) xs).1.length_eq,Nat.sub_le ..,?_,
    fun _ _ _ => ⟨Projection.length_le ..,Projection.size h _ _⟩⟩
  have bound := probe_bound (paired ds xs) xs
  rw [Nat.mul_sub,Nat.mul_one]
  omega

#print axioms resources
#print axioms lower
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Disjoint
