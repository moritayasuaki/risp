import HandlerSCTCut

/-!
Count the capped prices in one streamed cut visit. The list of orders
exists only in the proof. A pruned trial is charged just the prefix
price, since it never evaluates the price of a full order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Cut

open Sparse

variable {ds : List BDD} {xs l r p : List Var} {limit : Nat} {s : Sparse.State}

private def trialProfile (ds : List BDD) (front rest : List Var) (a : Choice) :
    Choice × List (List Var) :=
  let bound := price ds front + rest.length
  if a.cost ≤ bound then (a,[front])
  else
    let ys := front ++ rest
    let c := price ds ys
    let lo := min a.lower bound
    (if c < a.cost then ⟨ys,c,lo⟩ else {a with lower := lo},[front,ys])

private theorem trial_profile (ds : List BDD) (perm : (p ++ r).Perm xs) (a : Choice) :
    let q := trialProfile ds p r a
    q.1 = trial ds p r a ∧ q.2.length ≤ 2 ∧
      ∀ ys ∈ q.2, ys.length ≤ xs.length := by
  have len := perm.length_eq
  rw [List.length_append] at len
  simp only [trialProfile,trial]
  split <;> simp <;> omega

private def extendProfile (ds : List BDD) (p r : List Var) :
    List Var → Choice → Choice × List (List Var)
  | [], a => (a,[])
  | v :: vs, a =>
    let first := trialProfile ds (p ++ [v]) (r.erase v) a
    let next := extendProfile ds p r vs first.1
    (next.1,first.2 ++ next.2)

private theorem extend_profile (ds : List BDD) (perm : (p ++ r).Perm xs)
    (vs : List Var) (sub : vs ⊆ r) (a : Choice) :
    let q := extendProfile ds p r vs a
    q.1 = extendAll ds p r vs a ∧ q.2.length ≤ 2 * vs.length ∧
      ∀ ys ∈ q.2, ys.length ≤ xs.length := by
  induction vs generalizing a with
  | nil => simp [extendProfile,extendAll]
  | cons v vs ih =>
    have whole : ((p ++ [v]) ++ r.erase v).Perm xs := by
      rw [List.append_assoc]
      exact ((List.perm_cons_erase (sub List.mem_cons_self)).symm.append_left p).trans perm
    obtain ⟨eq,first,head⟩ := trial_profile ds whole a
    obtain ⟨same,next,tail⟩ := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
      (trial ds (p ++ [v]) (r.erase v) a)
    simp only [extendProfile,extendAll,eq,same,true_and,List.length_append,List.length_cons]
    refine ⟨by omega,?_⟩
    intro ys hy
    exact (List.mem_append.mp hy).elim (head _) (tail _)

def visitProfile (ds : List BDD) (xs : List Var) (s : Sparse.State)
    (l r : List Var) (a : Report) : Report × List (List Var) :=
  let ys := key xs l
  let p := Sparse.pick ds s.table ys ys
  let best := if r.isEmpty then trialProfile ds p [] a.toChoice
              else extendProfile ds p r r a.toChoice
  (⟨best.1,a.visits + 1⟩,pickOrders ds s.table ys ys ++ best.2)

/-- The k-subset costs two prices per candidate last test. The remaining
n−k variables each cost at most two more. If the subset exhausts the
support, a single trial replaces the loop over remaining tests. -/
theorem visit_profile (h : Live ds xs) (safe : Safe ds xs limit s)
    (perm : (l ++ r).Perm xs) (a : Report) :
    let q := visitProfile ds xs s l r a
    q.1 = visit ds xs s l r a ∧ q.2.length ≤ 2 * xs.length + 2 ∧
      ∀ ys ∈ q.2, ys.length ≤ xs.length := by
  obtain ⟨order,size,orders⟩ := pick_orders (xs := key xs l) safe (key xs l) (fun _ h => h)
  have keys := key_perm h perm
  have full := ((order.trans keys.symm).append_right r).trans perm
  have len := perm.length_eq
  rw [List.length_append,keys.length_eq] at len
  have short (ys) (hy : ys ∈ pickOrders ds s.table (key xs l) (key xs l)) :
      ys.length ≤ xs.length := by
    rw [(orders ys hy).length_eq]
    omega
  cases r with
  | nil =>
    obtain ⟨eq,le,cap⟩ := trial_profile ds full a.toChoice
    simp only [visitProfile,visit,List.isEmpty_nil,if_true,eq,true_and,List.length_append,size]
    refine ⟨by omega,?_⟩
    intro ys hy
    exact (List.mem_append.mp hy).elim (short _) (cap _)
  | cons v vs =>
    obtain ⟨eq,le,cap⟩ := extend_profile ds full (v :: vs) (fun _ h => h) a.toChoice
    simp only [visitProfile,visit,List.isEmpty_cons,Bool.false_eq_true,if_false,eq,true_and,
      List.length_append,size]
    refine ⟨by omega,?_⟩
    intro ys hy
    exact (List.mem_append.mp hy).elim (short _) (cap _)

/-- Every charged price traverses at most n levels. All its frontiers
combined have polynomially many references even without sharing. -/
theorem visit_resources (h : Live ds xs) (safe : Safe ds xs limit s)
    (perm : (l ++ r).Perm xs) (a : Report) :
    let q := visitProfile ds xs s l r a
    let n := xs.length
    let width := ds.length + count ds
    q.1 = visit ds xs s l r a ∧ q.2.length ≤ 2*n+2 ∧
      ∀ ys ∈ q.2, let t := cappedProfile ds ys (count ds)
        ys.length ≤ n ∧ t.value = price ds ys ∧ t.steps ≤ n ∧
        t.roots ≤ (3*n+1) * width ∧ t.misses ≤ n * (width * count ds) := by
  obtain ⟨eq,len,short⟩ := visit_profile h safe perm a
  refine ⟨eq,len,?_⟩
  intro ys hy
  have le := short ys hy
  obtain ⟨value,steps,roots,_,misses⟩ := capped_resources h ys (Nat.le_refl _)
  exact ⟨le,value,Nat.le_trans steps le,
    Nat.le_trans roots (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)),
    Nat.le_trans misses (Nat.mul_le_mul_right _ le)⟩

#print axioms visit_profile
#print axioms visit_resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Cut
