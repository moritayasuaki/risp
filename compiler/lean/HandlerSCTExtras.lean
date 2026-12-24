import HandlerSCTPaid
import HandlerSCTClosed

/-!
Search for missing decisions. Whenever peeling stalls, any competing
order pays for at least one of the returned cofactors. Add that cofactor
as a root and restart peeling on *all* tests. No prefix is forced.
The search tree has branching factor at most n and depth at most k.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Extras

open Matching Closed

structure Report where
  order : List Var
  cost : Nat
  visits : Nat
  deriving Repr

def walk (visit : BDD → Report) (stop : Report) : List BDD → Report
  | [] => stop
  | d :: ds =>
    let a := visit d
    let b := walk visit stop ds
    { (if a.cost ≤ b.cost then a else b) with visits := a.visits + b.visits }

def run (ds : List BDD) (xs : List Var) (k : Nat) : Report :=
  let r := (decisions ds).length
  match peel ds xs.length xs with
  | .order ys => ⟨ys,r,1⟩
  | .stuck us =>
    match k with
    | 0 => ⟨xs,r+1,1⟩
    | k+1 => walk (fun d => run (d :: ds) xs k) ⟨xs,r+(k+1)+1,1⟩ (branches ds us)

variable {ds : List BDD} {xs : List Var} {k : Nat}

def Realized (ds : List BDD) (xs : List Var) (limit : Nat) (a : Report) :=
  a.cost < limit → a.order.Perm xs ∧ problem.cost ds a.order ≤ a.cost

private theorem walk_spec {limit : Nat} {visit : BDD → Report} {stop : Report}
    (init : Realized ds xs limit stop) {bs : List BDD}
    (good : ∀ d ∈ bs, Realized ds xs limit (visit d)) :
    Realized ds xs limit (walk visit stop bs) ∧
    ∀ d ∈ bs, (walk visit stop bs).cost ≤ (visit d).cost := by
  induction bs with
  | nil => exact ⟨init,by simp⟩
  | cons b bs ih =>
    obtain ⟨ok,low⟩ := ih (fun d hd => good d (List.mem_cons_of_mem _ hd))
    rw [walk]
    dsimp only
    split
    · rename_i le
      refine ⟨good _ List.mem_cons_self,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | mem
      · exact Nat.le_refl _
      · exact Nat.le_trans le (low d mem)
    · rename_i lt
      refine ⟨ok,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | mem
      · exact Nat.le_of_not_ge lt
      · exact low d mem

/-- The sentinel r+k+1 is a proved lower bound on failure.
Every smaller result is attained on the original forest. -/
theorem exact_run (h : Live ds xs) (k : Nat) :
    Realized ds xs ((decisions ds).length + k + 1) (run ds xs k) ∧
      ∀ ys, ys.Perm xs → (run ds xs k).cost ≤ problem.cost ds ys := by
  induction k generalizing ds with
  | zero =>
    have spec := peel_spec ds xs xs.length rfl
    rw [run]
    split
    · rename_i ys order
      rw [order] at spec
      obtain ⟨p,safe⟩ := spec
      exact ⟨fun _ => ⟨p,Nat.le_of_eq (success (h.perm p) safe)⟩,fun _ p => least (h.perm p)⟩
    · rename_i us stuck
      rw [stuck] at spec
      obtain ⟨ne,sub,bad⟩ := spec
      exact ⟨fun lt => (Nat.lt_irrefl _ lt).elim,fun _ p => stuck_lower h ne sub bad p⟩
  | succ k ih =>
    rw [run]
    split
    · rename_i ys order
      have spec := peel_spec ds xs xs.length rfl
      rw [order] at spec
      obtain ⟨p,safe⟩ := spec
      exact ⟨fun _ => ⟨p,Nat.le_of_eq (success (h.perm p) safe)⟩,fun _ p => least (h.perm p)⟩
    · rename_i us stuck
      let limit := (decisions ds).length + (k+1) + 1
      let visit := fun d => run (d :: ds) xs k
      have good : ∀ d ∈ branches ds us, Realized ds xs limit (visit d) := by
        intro d mem lt
        obtain ⟨live,len⟩ := valid_child h mem
        obtain ⟨perm,le⟩ := (ih live).1 (by rw [len]; simpa [limit,visit,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm] using lt)
        exact ⟨perm,Nat.le_trans (Paid.subset (live.perm perm) (h.perm perm)
          (List.subset_cons_of_subset _ (List.Subset.refl _))) le⟩
      have init : Realized ds xs limit ⟨xs,limit,1⟩ := fun lt => (Nat.lt_irrefl _ lt).elim
      obtain ⟨ok,low⟩ := walk_spec init good
      refine ⟨ok,?_⟩
      intro ys p
      obtain ⟨d,mem,paid⟩ := covers h p stuck
      have live := (valid_child h mem).1
      exact Nat.le_trans (low d mem) (Nat.le_trans ((ih live).2 ys p)
        (Paid.include (h.perm p) (live.perm p) paid))

private theorem walk_bound {visit : BDD → Report} (stop : Report) {bs : List BDD}
    {n : Nat} (small : ∀ d ∈ bs, (visit d).visits ≤ n) :
    (walk visit stop bs).visits ≤ bs.length * n + stop.visits := by
  induction bs with
  | nil => simp [walk]
  | cons d bs ih =>
    have a := small d List.mem_cons_self
    have b := ih (fun e he => small e (List.mem_cons_of_mem _ he))
    simp only [walk,List.length_cons,Nat.succ_mul]
    omega

theorem work (ds : List BDD) (xs : List Var) (k : Nat) :
    (run ds xs k).visits ≤ (xs.length + 1)^k := by
  induction k generalizing ds with
  | zero => rw [run]; split <;> exact Nat.le_refl _
  | succ k ih =>
    have pos : 0 < (xs.length+1)^k := Nat.pow_pos (by omega)
    rw [run,Nat.pow_succ,Nat.mul_comm,Nat.succ_mul]
    split
    · simp only; omega
    · rename_i us stuck
      have len := Nat.le_trans (branches_length ds us) (stuck_sub stuck).2
      exact Nat.le_trans (walk_bound _ (fun d _ => ih (d :: ds)))
        (Nat.add_le_add (Nat.mul_le_mul_right _ len) pos)

def level (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if (n+1)^(k+1) ≤ 2^n then k+1 else level n k

theorem level_bound (n k : Nat) :
    level n k ≤ k ∧ (n+1)^level n k ≤ 2^n := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.pow_pos (by decide)⟩
  | succ k ih =>
    rw [level]
    split
    · exact ⟨Nat.le_refl _,by assumption⟩
    · exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩

theorem level_max {n b k : Nat} (fits : (n+1)^b ≤ 2^n) (len : b ≤ k) :
    b ≤ level n k := by
  induction k with
  | zero => exact len
  | succ k ih =>
    rw [level]
    split
    · exact len
    · rename_i over
      apply ih
      by_cases eq : b = k+1
      · exact (over (eq ▸ fits)).elim
      · omega

def certify (ds : List BDD) (xs : List Var) (k : Nat) (a : Report) : Option Space.Result :=
  if a.cost < (decisions ds).length + k + 1 then some ⟨a.order,a.cost,0,0⟩
  else if count ds ≤ a.cost then some ⟨xs,count ds,0,0⟩ else none

def solve (ds : List BDD) (xs : List Var) :=
  let k := level xs.length xs.length
  let a := run ds xs k
  (certify ds xs k a,a.visits)

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (hit : (solve ds xs).1 = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  obtain ⟨ok,low⟩ := exact_run h (level xs.length xs.length)
  simp only [solve,certify] at hit
  split at hit
  · rename_i lt
    cases hit
    obtain ⟨p,le⟩ := ok lt
    exact ⟨p,Nat.le_antisymm (low _ p) le,low,rfl,rfl⟩
  split at hit
  · rename_i le
    cases hit
    exact ⟨.rfl,(baseline h sorted).symm,fun _ p => Nat.le_trans le (low _ p),rfl,rfl⟩
  · contradiction

/-- Completeness depends on the optimal cost. The input order itself
may be arbitrarily worse than the supplied witness. -/
theorem complete (h : Live ds xs) {ys : List Var} (p : ys.Perm xs)
    (fits : problem.cost ds ys ≤ (decisions ds).length + level xs.length xs.length ∨
      count ds ≤ (decisions ds).length + level xs.length xs.length + 1) :
    (solve ds xs).1.isSome = true := by
  have le := (exact_run h (level xs.length xs.length)).2 ys p
  simp only [solve,certify]
  split
  · rfl
  split
  · rfl
  · omega

theorem visits_bound (ds : List BDD) (xs : List Var) :
    (solve ds xs).2 ≤ 2^xs.length :=
  Nat.le_trans (work ..) (level_bound ..).2

/-- Forests along an active recursive call chain. Siblings are
visited sequentially and never added to a global table. -/
inductive Path (xs : List Var) (roots : List BDD) : Nat → List BDD → Prop
  | start : Path xs roots 0 roots
  | child {ds us d i} : Path xs roots i ds →
      peel ds xs.length xs = .stuck us → d ∈ branches ds us →
      Path xs roots (i+1) (d :: ds)

theorem space {roots : List BDD} (h : Live roots xs) (path : Path xs roots k ds)
    (depth : k ≤ level xs.length xs.length) :
    Live ds xs ∧ Space.Small (count roots) ds ∧ ds.length ≤ roots.length + xs.length ∧
    ∀ us, peel ds xs.length xs = .stuck us →
      (branches ds us).length ≤ xs.length ∧ ∀ d ∈ branches ds us, count [d] ≤ count roots := by
  have aux : Live ds xs ∧ Space.Small (count roots) ds ∧ ds.length = roots.length + k := by
    clear depth
    induction path with
    | start => exact ⟨h,Space.small_start h.red,rfl⟩
    | child _ _ mem ih =>
      obtain ⟨live,small,len⟩ := ih
      have childLive := (valid_child live mem).1
      refine ⟨childLive,⟨childLive.red,?_⟩,by simp [len,Nat.add_assoc]⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact child_size small mem
      · exact small.2 _ he
  obtain ⟨live,small,len⟩ := aux
  have cap := Nat.le_trans depth (level_bound ..).1
  exact ⟨live,small,by omega,fun _ stuck =>
    ⟨Nat.le_trans (branches_length ..) (stuck_sub stuck).2,fun _ mem => child_size small mem⟩⟩

#print axioms exact_run
#print axioms optimal
#print axioms complete
#print axioms visits_bound
#print axioms space
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Extras
