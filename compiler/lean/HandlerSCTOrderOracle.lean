import HandlerSCTAdaptive

/-!
Search-to-decision reduction for exact variable ordering on a shared forest.
The oracle answers whether a prescribed prefix admits a completion strictly
below a budget. We count calls, with no assumption about their running time.
The production optimizer does not use this oracle.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.OrderOracle

abbrev Oracle := List Var → Nat → Bool

def Can (ds : List BDD) (xs front : List Var) (limit : Nat) : Prop :=
  ∃ tail : List Var, (front ++ tail).Perm xs ∧ problem.cost ds (front ++ tail) < limit

/-- An executable check of one proposed completion. Check the permutation
before evaluating a price. A successful witness uses exactly n tests in all. -/
def check (ds : List BDD) (xs front tail : List Var) (limit : Nat) : Bool :=
  let order := front ++ tail
  order.isPerm xs && decide (Sparse.capped ds order limit < limit)

def Correct (ds : List BDD) (xs : List Var) (ask : Oracle) : Prop :=
  ∀ front : List Var, front.length ≤ xs.length → ∀ limit, limit ≤ count ds →
    (ask front limit = true ↔ Can ds xs front limit)

variable {ds : List BDD} {xs front rest : List Var} {limit : Nat} {ask : Oracle}

theorem witness_iff :
    Can ds xs front limit ↔ ∃ tail : List Var, front.length + tail.length = xs.length ∧
      check ds xs front tail limit = true := by
  simp only [Can,check,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq,Sparse.capped_eq]
  constructor
  · rintro ⟨tail,p,lt⟩
    exact ⟨tail,by simpa using p.length_eq,p,by omega⟩
  · rintro ⟨tail,_,p,lt⟩
    exact ⟨tail,p,by omega⟩

/-- Bounds on the capped price calculation for a length-correct witness.
An unsuccessful certificate can also be checked within these bounds. -/
theorem check_resources (h : Live ds xs) (cap : limit ≤ count ds)
    {tail : List Var} (size : front.length + tail.length = xs.length) :
    let a := Sparse.cappedProfile ds (front ++ tail) limit
    let width := ds.length + count ds
    a.value = Sparse.capped ds (front ++ tail) limit ∧ a.steps ≤ xs.length ∧
    a.roots ≤ (3*xs.length+1)*width ∧ a.misses ≤ xs.length*(width*count ds) := by
  obtain ⟨eq,steps,roots,_,misses⟩ := Sparse.capped_resources h (front ++ tail) cap
  rw [List.length_append,size] at steps roots misses
  exact ⟨eq,steps,roots,misses⟩

structure Probe (α : Type) where
  value : α
  calls : Nat

/-- Start from the input order's node count. Each positive reply
decreases the incumbent by one, so there are at most M queries. -/
def tighten (ask : Oracle) : Nat → Probe Nat
  | 0 => ⟨0,0⟩
  | m+1 =>
    if ask [] (m+1) then
      let t := tighten ask m
      ⟨t.value,t.calls+1⟩
    else ⟨m+1,1⟩

private theorem tighten_spec (ok : Correct ds xs ask) (m : Nat) (cap : m ≤ count ds)
    (possible : Can ds xs [] (m+1)) :
    let t := tighten ask m
    t.calls ≤ m ∧ t.value ≤ m ∧ Can ds xs [] (t.value+1) ∧
      ∀ ys, ys.Perm xs → t.value ≤ problem.cost ds ys := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,possible,fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
    simp only [tighten]
    split
    · rename_i yes
      obtain ⟨calls,smaller,feasible,optimal⟩ :=
        ih (by omega) ((ok [] (Nat.zero_le _) _ cap).mp yes)
      exact ⟨Nat.succ_le_succ calls,Nat.le_succ_of_le smaller,feasible,optimal⟩
    · rename_i no
      refine ⟨Nat.succ_pos _,Nat.le_refl _,possible,fun ys p => Nat.le_of_not_gt fun lt => ?_⟩
      exact no ((ok [] (Nat.zero_le _) _ cap).mpr ⟨ys,p,lt⟩)

def choose (ask : Oracle) (front : List Var) (limit : Nat) : List Var → Probe (Option Var)
  | [] => ⟨none,0⟩
  | v :: vs =>
    if ask (front ++ [v]) limit then ⟨some v,1⟩ else
      let t := choose ask front limit vs
      ⟨t.value,t.calls+1⟩

private theorem choose_spec (ok : Correct ds xs ask) (cap : limit ≤ count ds)
    (room : front.length < xs.length)
    (possible : ∃ v ∈ rest, Can ds xs (front ++ [v]) limit) :
    let a := choose ask front limit rest
    a.calls ≤ rest.length ∧ ∃ v ∈ rest, a.value = some v ∧ Can ds xs (front ++ [v]) limit := by
  induction rest with
  | nil => simp at possible
  | cons v vs ih =>
    have answer := ok (front ++ [v]) (by simp; omega) limit cap
    simp only [choose,List.length_cons]
    split
    · rename_i yes
      exact ⟨Nat.succ_pos _,v,List.mem_cons_self,rfl,answer.mp yes⟩
    · rename_i no
      obtain ⟨w,mem,can⟩ := possible
      have tail : w ∈ vs :=
        (List.mem_cons.mp mem).resolve_left (fun e => no (answer.mpr (e ▸ can)))
      obtain ⟨le,u,hu,eq,feasible⟩ := ih ⟨w,tail,can⟩
      exact ⟨Nat.succ_le_succ le,u,List.mem_cons_of_mem _ hu,eq,feasible⟩

def recover (ask : Oracle) (limit : Nat) :
    Nat → List Var → List Var → Probe (List Var)
  | 0, front, _ => ⟨front,0⟩
  | n+1, front, rest =>
    let a := choose ask front limit rest
    match a.value with
    | none => ⟨front,a.calls⟩
    | some v =>
      let t := recover ask limit n (front ++ [v]) (rest.erase v)
      ⟨t.value,a.calls+t.calls⟩

private theorem recover_spec (ok : Correct ds xs ask) (cap : limit ≤ count ds)
    (n : Nat) (len : rest.length = n) (p : (front ++ rest).Perm xs)
    (possible : Can ds xs front limit) :
    let t := recover ask limit n front rest
    t.value.Perm xs ∧ problem.cost ds t.value < limit ∧ 2*t.calls ≤ n*(n+1) := by
  induction n generalizing front rest with
  | zero =>
    have nil := List.length_eq_zero_iff.mp len
    subst rest
    rw [List.append_nil] at p
    obtain ⟨tail,pt,lt⟩ := possible
    have eq : tail = [] := List.perm_nil.mp ((List.perm_append_left_iff front).mp
      (by simpa using pt.trans p.symm))
    rw [eq,List.append_nil] at lt
    exact ⟨p,lt,Nat.le_refl _⟩
  | succ n ih =>
    have size := p.length_eq
    rw [List.length_append,len] at size
    have next : ∃ v ∈ rest, Can ds xs (front ++ [v]) limit := by
      obtain ⟨tail,pt,lt⟩ := possible
      have order := (List.perm_append_left_iff front).mp (pt.trans p.symm)
      cases tail with
      | nil =>
        have := order.length_eq
        simp [len] at this
      | cons v vs =>
        refine ⟨v,order.subset List.mem_cons_self,vs,?_⟩
        simpa using And.intro pt lt
    obtain ⟨calls,v,hv,yes,can⟩ := choose_spec ok cap (by omega) next
    have perm : (front ++ [v] ++ rest.erase v).Perm xs := by
      rw [List.append_assoc]
      exact ((List.perm_cons_erase hv).symm.append_left front).trans p
    obtain ⟨valid,lt,work⟩ := ih (by rw [List.length_erase_of_mem hv,len]; rfl) perm can
    simp only [recover,yes]
    refine ⟨valid,lt,?_⟩
    rw [Nat.mul_add,Nat.mul_succ (n+1),Nat.succ_mul n]
    omega

structure Result where
  order : List Var
  cost : Nat
  calls : Nat

/-- A cost-only tie at M always permits returning the input order.
This avoids asking any completion question with budget above M. -/
def solve (ds : List BDD) (xs : List Var) (ask : Oracle) : Result :=
  let t := tighten ask (count ds)
  if t.value < count ds then
    let r := recover ask (t.value+1) xs.length [] xs
    ⟨r.value,t.value,t.calls+r.calls⟩
  else ⟨xs,count ds,t.calls⟩

theorem solve_spec (h : Live ds xs) (sorted : xs.Pairwise Before)
    (ok : Correct ds xs ask) :
    let a := solve ds xs ask
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
    (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧
      a.calls ≤ count ds + xs.length*(xs.length+1)/2 := by
  have base := baseline h sorted
  have start : Can ds xs [] (count ds + 1) := ⟨xs,.rfl,by simp [base]⟩
  obtain ⟨calls,le,can,best⟩ := tighten_spec ok _ (Nat.le_refl _) start
  simp only [solve]
  split
  · rename_i lt
    obtain ⟨valid,cost,work⟩ := recover_spec (front := []) ok lt xs.length rfl (.refl xs) can
    have low := best _ valid
    exact ⟨valid,Nat.le_antisymm low (Nat.le_of_lt_succ cost),best,
      Nat.add_le_add calls ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        (by rwa [Nat.mul_comm]))⟩
  · rename_i ge
    have eq := Nat.le_antisymm le (Nat.le_of_not_gt ge)
    rw [eq] at best
    exact ⟨.rfl,base.symm,best,Nat.le_trans calls (Nat.le_add_right ..)⟩

#print axioms witness_iff
#print axioms check_resources
#print axioms solve_spec
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.OrderOracle
