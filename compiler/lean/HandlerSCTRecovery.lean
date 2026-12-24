import HandlerSCTCapped

/-!
After sparse overflow, move each variable to the front, to the back,
and one position later, keeping other variables in order. Every
competitor must pay for its first two levels and at least the residual
lower bound. Matching the minimum of those bounds certifies a global
optimum. Otherwise the caller can continue exact search.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Recovery

def candidate (xs : List Var) (v : Var) := v :: xs.erase v

def moveRight (v : Var) : List Var → List Var
  | [] => []
  | x :: xs =>
    if v = x then
      match xs with
      | [] => [x]
      | y :: ys => y :: x :: ys
    else x :: moveRight v xs

theorem right_perm (v : Var) (xs : List Var) : (moveRight v xs).Perm xs := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    rw [moveRight.eq_def]
    dsimp only
    split
    · cases xs with
      | nil => exact .rfl
      | cons y ys => exact List.Perm.swap x y ys
    · exact ih.cons x

def firstBound (ds : List BDD) (xs : List Var) (v : Var) :=
  let level := problem.step ds v
  level.1 + problem.bound level.2 (xs.erase v)

private def foldBounds (ds : List BDD) (xs : List Var) (seed : Nat) : List Var → Nat
  | [] => seed
  | v :: vs => min (firstBound ds xs v) (foldBounds ds xs seed vs)

def residual (ds : List BDD) (xs : List Var) :=
  match xs with
  | [] => 0
  | v :: vs => foldBounds ds xs (firstBound ds xs v) vs

def twoBound (ds : List BDD) (xs : List Var) (v : Var) :=
  let level := problem.step ds v
  level.1 + residual level.2 (xs.erase v)

structure Pick where
  order : List Var
  cost : Nat

structure Search extends Pick where
  lower : Nat
  trials : Nat

private def offer (old : Pick) (order : List Var) (price : Nat) : Pick :=
  if price < old.cost then ⟨order,price⟩ else old

private def afterFirst (level : Nat × List BDD) (rest : List Var) (limit : Nat) :=
  if limit ≤ level.1 then limit
  else level.1 + Sparse.capped level.2 rest (limit - level.1)

private theorem trial_price (ds : List BDD) (xs : List Var) (v : Var) (limit : Nat) :
    afterFirst (problem.step ds v) (xs.erase v) limit =
      Sparse.capped ds (candidate xs v) limit := by
  rw [candidate,Sparse.capped,afterFirst]
  by_cases zero : limit = 0
  · simp [zero]
  · rw [if_neg zero]

/-- Share the first split between the price and the lower bound.
All trial prices saturate at the original cost. Strict improvement
keeps the input order on ties, even when a trial saturates. -/
def scan (ds : List BDD) (xs : List Var) (limit : Nat) : List Var → Search
  | [] => ⟨⟨xs,limit⟩,limit,0⟩
  | v :: vs =>
    let prior := scan ds xs limit vs
    let rest := xs.erase v
    let level := problem.step ds v
    let lower := min prior.lower (level.1 + residual level.2 rest)
    let first := offer prior.toPick (v :: rest) (afterFirst level rest limit)
    let last := rest ++ [v]
    let second := offer first last (Sparse.capped ds last limit)
    let right := moveRight v xs
    ⟨offer second right (Sparse.capped ds right limit),lower,prior.trials+3⟩

def solve (ds : List BDD) (xs : List Var) : Option Space.Result :=
  let a := scan ds xs (count ds) xs
  if a.cost = a.lower then some ⟨a.order,a.cost,0,0⟩ else none

variable {ds : List BDD} {xs : List Var} {a : Space.Result}

theorem first_bound (h : Live ds xs) {v : Var} {ys : List Var} (p : (v :: ys).Perm xs) :
    firstBound ds xs v ≤ problem.cost ds (v :: ys) := by
  have front := List.perm_cons_erase (p.subset List.mem_cons_self)
  have tail := (p.trans front).cons_inv
  rw [firstBound,Problem.cost,problem_step]
  exact Nat.add_le_add_left ((h.perm front.symm).step.bound tail) _

private theorem fold_le (ds : List BDD) (xs : List Var) (seed : Nat) (vs : List Var) :
    foldBounds ds xs seed vs ≤ seed ∧
      ∀ v ∈ vs, foldBounds ds xs seed vs ≤ firstBound ds xs v := by
  induction vs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    rw [foldBounds]
    refine ⟨Nat.le_trans (Nat.min_le_right ..) ih.1,?_⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (ih.2 _ tail)

private theorem residual_bound (h : Live ds xs) {ys : List Var} (p : ys.Perm xs) :
    residual ds xs ≤ problem.cost ds ys := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons v vs =>
    cases ys with
    | nil => simp at p
    | cons w ws =>
      apply Nat.le_trans _ (first_bound h p)
      obtain ⟨head,tail⟩ := fold_le ds (v :: vs) (firstBound ds (v :: vs) v) vs
      rcases List.mem_cons.mp (p.subset List.mem_cons_self) with rfl|mem
      · exact head
      · exact tail _ mem

theorem two_bound (h : Live ds xs) {v : Var} {ys : List Var} (p : (v :: ys).Perm xs) :
    twoBound ds xs v ≤ problem.cost ds (v :: ys) := by
  have front := List.perm_cons_erase (p.subset List.mem_cons_self)
  have tail := (p.trans front).cons_inv
  rw [twoBound,Problem.cost,problem_step]
  exact Nat.add_le_add_left (residual_bound (h.perm front.symm).step tail) _

private def Valid (ds : List BDD) (xs : List Var) (p : Pick) :=
  p.order.Perm xs ∧ p.cost = problem.cost ds p.order ∧ p.cost ≤ count ds

private theorem offer_valid {old : Pick} (ok : Valid ds xs old)
    {ys : List Var} (p : ys.Perm xs) :
    Valid ds xs (offer old ys (Sparse.capped ds ys (count ds))) := by
  rw [offer,Sparse.capped_eq]
  split
  · have := ok.2.2
    exact ⟨p,by simp only; omega,by simp only; omega⟩
  · exact ok

private theorem scan_spec (h : Live ds xs) (sorted : xs.Pairwise Before)
    (vs : List Var) (sub : vs ⊆ xs) :
    let b := scan ds xs (count ds) vs
    Valid ds xs b.toPick ∧ b.lower ≤ count ds ∧ ∀ v ∈ vs, b.lower ≤ twoBound ds xs v := by
  induction vs with
  | nil => exact ⟨⟨.rfl,(baseline h sorted).symm,Nat.le_refl _⟩,Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    obtain ⟨valid,lo,all⟩ := ih fun _ h => sub (List.mem_cons_of_mem _ h)
    let prior := scan ds xs (count ds) vs
    let lower := min prior.lower (twoBound ds xs v)
    have le : lower ≤ count ds := Nat.le_trans (Nat.min_le_left ..) lo
    have low : ∀ w ∈ v :: vs, lower ≤ twoBound ds xs w := by
      intro w mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact Nat.min_le_right ..
      · exact Nat.le_trans (Nat.min_le_left ..) (all w tail)
    rw [scan]
    dsimp only
    rw [trial_price,candidate]
    have front := (List.perm_cons_erase (sub List.mem_cons_self)).symm
    have back : (xs.erase v ++ [v]).Perm xs := List.perm_append_comm.trans front
    exact ⟨offer_valid (offer_valid (offer_valid valid front) back) (right_perm v xs),le,low⟩

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) (ok : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  obtain ⟨⟨perm,price,_⟩,le,low⟩ := scan_spec h sorted xs (fun _ h => h)
  unfold solve at ok
  dsimp only at ok
  split at ok
  · rename_i meets
    cases ok
    refine ⟨perm,price,?_,rfl,rfl⟩
    intro ys p
    change (scan ds xs (count ds) xs).cost ≤ _
    rw [meets]
    cases ys with
    | nil =>
      have empty : xs = [] := List.perm_nil.mp p.symm
      exact Nat.le_trans le (Nat.le_of_eq ((baseline h sorted).symm.trans
        (congrArg (problem.cost ds) empty)))
    | cons v vs => exact Nat.le_trans (low v (p.subset List.mem_cons_self)) (two_bound h p)
  · contradiction

theorem trials (ds : List BDD) (xs vs : List Var) (limit : Nat) :
    (scan ds xs limit vs).trials = 3 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [scan,List.length_cons,ih,Nat.mul_succ]

/-- After a first move, each remaining variable contributes one
second-level bound. This charges all ordered pairs, without sharing. -/
theorem second_count (xs : List Var) :
    (xs.map fun v => (xs.erase v).length).sum = xs.length * (xs.length - 1) := by
  suffices ∀ vs : List Var, vs ⊆ xs →
      (vs.map fun v => (xs.erase v).length).sum = vs.length * (xs.length - 1) from
    this xs (fun _ h => h)
  intro vs sub
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,List.length_erase_of_mem (sub List.mem_cons_self),
      ih (fun _ h => sub (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Each successive restriction can at most double the number of
roots. Every individual output DAG still fits in the original DAG. -/
theorem lookahead_space (h : Live ds xs) (v w : Var) :
    let first := (problem.step ds v).2
    let second := (problem.step first w).2
    first.length ≤ 2 * ds.length ∧ count first ≤ 2 * ds.length * count ds ∧
      second.length ≤ 4 * ds.length ∧ count second ≤ 4 * ds.length * count ds := by
  intro first second
  have small := (Space.small_start h.red).step v
  have one := Space.step_double ds v
  have two : second.length ≤ 4 * ds.length := by
    have := Space.step_double first w
    unfold second first at *
    omega
  exact ⟨one,Nat.le_trans small.forest (Nat.mul_le_mul_right _ one),
    two,Nat.le_trans (small.step w).forest (Nat.mul_le_mul_right _ two)⟩

/-- The three proposals for a given variable are full orders. Consequently
each capped traversal takes at most n level steps, including unsuccessful
trials. The lower-bound computation is counted separately above. -/
theorem resources (h : Live ds xs) :
    let width := ds.length + count ds
    let n := xs.length
    (scan ds xs (count ds) xs).trials = 3 * n ∧
      ∀ v ∈ xs, ∀ ys ∈ [candidate xs v, xs.erase v ++ [v], moveRight v xs],
        let p := Sparse.cappedProfile ds ys (count ds)
        ys.length = n ∧ p.steps ≤ n ∧ p.roots ≤ (3*n+1) * width ∧
          p.misses ≤ n * (width * count ds) := by
  intro width n
  refine ⟨trials ..,?_⟩
  intro v mem ys hy p
  have front := (List.perm_cons_erase mem).symm
  have perm : ys.Perm xs := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact front
    · exact List.perm_append_comm.trans front
    · exact right_perm ..
  obtain ⟨_,steps,roots,_,misses⟩ := Sparse.capped_resources h ys (Nat.le_refl _)
  rw [perm.length_eq] at steps roots misses
  exact ⟨perm.length_eq,steps,roots,misses⟩

#print axioms first_bound
#print axioms two_bound
#print axioms optimal
#print axioms trials
#print axioms second_count
#print axioms lookahead_space
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Recovery
