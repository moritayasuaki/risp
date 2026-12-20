import HandlerSCTPolynomial

/-!
Price an ordered prefix up to an exclusive ceiling. Once a level
exhausts the budget there is no reason to construct later frontiers.
Even when the uncapped order would have an exponentially large DAG,
the affordable prefix and its immediate children have polynomial size.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

open Space

def capped (ds : List BDD) (xs : List Var) (limit : Nat) : Nat :=
  match xs with
  | [] => 0
  | v :: vs =>
    if limit = 0 then 0 else
    let level := problem.step ds v
    if limit ≤ level.1 then limit
    else level.1 + capped level.2 vs (limit - level.1)

theorem capped_eq (ds : List BDD) (xs : List Var) (limit : Nat) :
    capped ds xs limit = min limit (problem.cost ds xs) := by
  induction xs generalizing ds limit with
  | nil => simp [capped,Problem.cost]
  | cons v vs ih =>
    simp only [capped,Problem.cost,ih]
    split
    · omega
    split <;> omega

/-- The precise recursive calls reached while pricing one prefix. -/
inductive CappedFrame (roots : List BDD) (vars : List Var) (limit : Nat) :
    List BDD → List Var → Nat → Prop
  | start : CappedFrame roots vars limit roots vars limit
  | next {ds v vs cap} (prev : CappedFrame roots vars limit ds (v :: vs) cap)
      (pass : (problem.step ds v).1 < cap) :
      CappedFrame roots vars limit (problem.step ds v).2 vs (cap - (problem.step ds v).1)

/-- Both the current frontier and a speculative split fit in polynomial
space, even when that split exhausts the ceiling. Each per-root cache
contains at most one key per decision in the original forest. -/
theorem capped_frame {roots ds : List BDD} {vars xs ys : List Var} {limit cap : Nat}
    (h : Live roots vars) (le : limit ≤ count roots)
    (f : CappedFrame roots xs limit ds ys cap) :
    let m := count roots
    let width := roots.length + m
    ds.length + cap ≤ width ∧ count ds ≤ width * m ∧
      ∀ v, count (problem.step ds v).2 ≤ 2 * width * m ∧
        ∀ d ∈ ds, (splitAt v d ∅).2.size ≤ m ∧
          count (cachedRoots (splitAt v d ∅).2) ≤ 2 * m := by
  intro m width
  have current : Small m ds ∧ ds.length + cap ≤ width := by
    induction f with
    | start => exact ⟨small_start h.red,Nat.add_le_add_left le _⟩
    | @next ds v vs cap prev pass ih =>
      have := step_width ds v
      exact ⟨ih.1.step v,by omega⟩
  obtain ⟨small,paid⟩ := current
  have len : ds.length ≤ width := by omega
  refine ⟨paid,Nat.le_trans small.forest (Nat.mul_le_mul_right m len),fun v => ⟨?_,?_⟩⟩
  · exact Nat.le_trans (small.step v).forest (Nat.mul_le_mul_right _
      (Nat.le_trans (step_double ds v) (Nat.mul_le_mul_left _ len)))
  · intro d hd
    exact ⟨Nat.le_trans (cofactor_cache v d) (small.2 d hd),
      Nat.le_trans (cofactor_cache_nodes v (small.1 d hd)) (Nat.mul_le_mul_left _ (small.2 d hd))⟩

/-- A proof-only traversal counts level splits and productive cofactor
cache misses. Charge the input and two children per root even on the
last step and even if all frontiers remain live until return. -/
structure CappedProfile where
  value : Nat
  steps : Nat
  roots : Nat
  misses : Nat

private def levelMisses (ds : List BDD) (v : Var) :=
  (ds.map fun d => splitMisses v d ∅).sum

def cappedProfile (ds : List BDD) (xs : List Var) (limit : Nat) : CappedProfile :=
  match xs with
  | [] => ⟨0,0,ds.length,0⟩
  | v :: vs =>
    if limit = 0 then ⟨0,0,ds.length,0⟩ else
    let level := problem.step ds v
    if limit ≤ level.1 then ⟨limit,1,3 * ds.length,levelMisses ds v⟩ else
      let tail := cappedProfile level.2 vs (limit - level.1)
      ⟨level.1 + tail.value,1 + tail.steps,3 * ds.length + tail.roots,
        levelMisses ds v + tail.misses⟩

private theorem level_bound {m : Nat} {ds : List BDD} (h : Small m ds) (v : Var) :
    levelMisses ds v ≤ ds.length * m := by
  induction ds with
  | nil => simp [levelMisses]
  | cons d ds ih =>
    have first := Nat.le_trans (cofactor_misses v d) (h.2 d List.mem_cons_self)
    have rest := ih ⟨fun x hx => h.1 x (List.mem_cons_of_mem d hx),
      fun x hx => h.2 x (List.mem_cons_of_mem d hx)⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add first rest

private theorem profile_bound {m width : Nat} {ds : List BDD} (xs : List Var)
    {limit : Nat} (h : Small m ds) (w : ds.length + limit ≤ width) :
    let a := cappedProfile ds xs limit
    a.value = capped ds xs limit ∧ a.steps ≤ xs.length ∧
      a.roots ≤ (3*xs.length + 1) * width ∧ a.misses ≤ xs.length * (width * m) := by
  induction xs generalizing ds limit with
  | nil => simp [cappedProfile,capped]; omega
  | cons v vs ih =>
    have here := Nat.le_trans (level_bound h v)
      (Nat.mul_le_mul_right m (show ds.length ≤ width by omega))
    simp only [cappedProfile,capped,List.length_cons,Nat.succ_mul vs.length,Nat.mul_succ 3 vs.length,
      Nat.add_mul,Nat.one_mul]
    split
    · simp only [true_and]; omega
    split
    · simp only [true_and]; omega
    have := step_width ds v
    obtain ⟨eq,steps,roots,misses⟩ := ih (limit := limit - (problem.step ds v).1)
      (h.step v) (by omega)
    rw [Nat.succ_mul] at roots
    simp only [eq,true_and]
    omega

/-- The prefix can be any list, including an unsuccessful candidate.
The bound charges one input-sized DAG for each root reference. -/
theorem capped_resources {ds : List BDD} {vars : List Var} (h : Live ds vars)
    (xs : List Var) {limit : Nat} (cap : limit ≤ count ds) :
    let a := cappedProfile ds xs limit
    let width := ds.length + count ds
    a.value = capped ds xs limit ∧ a.steps ≤ xs.length ∧
      a.roots ≤ (3*xs.length + 1) * width ∧
      a.roots * count ds ≤ (3*xs.length + 1) * width * count ds ∧
      a.misses ≤ xs.length * (width * count ds) := by
  obtain ⟨eq,steps,roots,misses⟩ := profile_bound xs (small_start h.red)
    (Nat.add_le_add_left cap ds.length)
  exact ⟨eq,steps,roots,Nat.mul_le_mul_right _ roots,misses⟩

#print axioms capped_eq
#print axioms capped_frame
#print axioms capped_resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
