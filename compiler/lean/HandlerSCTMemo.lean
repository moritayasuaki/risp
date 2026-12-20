import HandlerSCTDP
import HandlerSCTSubsets
import HandlerSCTDPBound

/-!
Bellman optimality for the executable subset search. Every cached
solution must work for *all* paths to its key. The residual functions
may be enumerated in different orders along those paths.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP

variable {roots ds es : List BDD} {vars xs : List Var} {w : Work} {c : Choice}

def Feasible (ds : List BDD) (xs : List Var) (c : Choice) :=
  c.order.Perm xs ∧ c.cost = problem.cost ds c.order

def Optimal (ds : List BDD) (xs : List Var) (c : Choice) :=
  Feasible ds xs c ∧ ∀ ys, ys.Perm xs → c.cost ≤ problem.cost ds ys

def Valid (roots : List BDD) (vars : List Var) (w : Work) :=
  (∀ {ds xs c}, Reachable roots vars ds xs → w.memo[xs]? = some c → Optimal ds xs c) ∧
  ∀ xs ∈ w.memo, ∃ ds, Reachable roots vars ds xs

private theorem empty_valid : Valid roots vars {} := by
  simp [Valid]

/-- Even if the next lookup fixes the eliminated tests in a different
order, the numerical optimum and the realizing suffix are still valid. -/
theorem Valid.save (ok : Valid roots vars w) (h : Reachable roots vars ds xs)
    (best : Optimal ds xs c) : Valid roots vars (DP.save w xs c) := by
  constructor
  case right =>
    intro ys mem
    rcases Std.HashMap.mem_insert.mp mem with same | old
    · obtain rfl := beq_iff_eq.mp same
      exact ⟨ds,h⟩
    · exact ok.2 ys old
  intro es ys b reach hit
  simp only [DP.save,Std.HashMap.getElem?_insert,beq_iff_eq] at hit
  split at hit
  · rename_i eq
    subst ys
    cases hit
    exact ⟨⟨best.1.1,best.1.2.trans (h.same_cost reach _)⟩,fun zs p =>
      Nat.le_trans (best.2 zs p) (Nat.le_of_eq (h.same_cost reach zs))⟩
  · exact ok.1 reach hit

private theorem loop_spec (h : Live ds xs) (visit : Var → Choice → Work → Choice × Work)
    (child : ∀ v ∈ xs, ∀ best, Feasible ds xs best → ∀ cache, Valid roots vars cache →
      let out := visit v best cache
      Valid roots vars out.2 ∧ Feasible ds xs out.1 ∧
        ∀ ys, (v :: ys).Perm xs → out.1.cost ≤ problem.cost ds (v :: ys))
    (vs : List Var) (sub : vs ⊆ xs) (best : Choice) (feas : Feasible ds xs best)
    (cache : Work) (ok : Valid roots vars cache) :
    let out := loop visit (problem.bound ds xs) vs best cache
    Valid roots vars out.2 ∧ Feasible ds xs out.1 ∧ out.1.cost ≤ best.cost ∧
      ∀ v ∈ vs, ∀ ys, (v :: ys).Perm xs → out.1.cost ≤ problem.cost ds (v :: ys) := by
  induction vs generalizing best cache with
  | nil => exact ⟨ok,feas,Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    rw [loop]
    split
    · rename_i tight
      exact ⟨ok,feas,Nat.le_refl _,fun _ _ _ p => Nat.le_trans tight (h.bound p)⟩
    · obtain ⟨mem,tail⟩ := List.cons_subset.mp sub
      obtain ⟨next,good,first⟩ := child v mem best feas cache ok
      let picked := if (visit v best cache).1.cost < best.cost then (visit v best cache).1 else best
      have pick : Feasible ds xs picked ∧ picked.cost ≤ best.cost ∧
          picked.cost ≤ (visit v best cache).1.cost := by
        unfold picked
        split
        · exact ⟨good,Nat.le_of_lt (by assumption),Nat.le_refl _⟩
        · exact ⟨feas,Nat.le_refl _,Nat.le_of_not_gt (by assumption)⟩
      obtain ⟨valid,chosen,better,rest⟩ := ih tail picked pick.1 _ next
      refine ⟨valid,chosen,Nat.le_trans better pick.2.1,?_⟩
      intro x hx ys p
      rcases List.mem_cons.mp hx with rfl | later
      · exact Nat.le_trans better (Nat.le_trans pick.2.2 (first _ p))
      · exact rest _ later _ p

theorem run_spec (sorted : vars.Pairwise Before) (n : Nat) (len : xs.length = n)
    (h : Reachable roots vars ds xs) (ok : Valid roots vars w) :
    Valid roots vars (run n ds xs w).2 ∧ Optimal ds xs (run n ds xs w).1 := by
  induction n generalizing ds xs w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rw [run]
    split
    · exact ⟨ok,ok.1 h (by assumption)⟩
    · have opt : Optimal ds [] ⟨[],0⟩ :=
        ⟨⟨.rfl,rfl⟩,fun _ _ => Nat.zero_le _⟩
      exact ⟨ok.save h opt,opt⟩
  | succ n ih =>
    rw [run]
    split
    · exact ⟨ok,ok.1 h (by assumption)⟩
    let visit := fun v (best : Choice) (cache : Work) =>
      let b := problem.step ds v
      let ys := xs.erase v
      if best.cost ≤ b.1 + problem.bound b.2 ys then
        (best,{cache with pruned := cache.pruned + 1})
      else
        let child := run n b.2 ys cache
        (Choice.mk (v :: child.1.order) (b.1 + child.1.cost),child.2)
    have child (v) (mem : v ∈ xs) (best) (feas : Feasible ds xs best)
        (cache) (valid : Valid roots vars cache) :
        Valid roots vars (visit v best cache).2 ∧ Feasible ds xs (visit v best cache).1 ∧
        ∀ ys, (v :: ys).Perm xs → (visit v best cache).1.cost ≤ problem.cost ds (v :: ys) := by
      have size : (xs.erase v).length = n := by rw [List.length_erase_of_mem mem,len]; rfl
      have p := List.perm_cons_erase mem
      have next := h.step mem
      simp only [visit]
      split
      · rename_i skip
        refine ⟨valid,feas,fun ys hy => ?_⟩
        exact Nat.le_trans skip (Nat.add_le_add_left
          (next.live.bound (hy.trans p).cons_inv) _)
      · obtain ⟨valid',⟨perm,score⟩,minimal⟩ := ih size next valid
        refine ⟨valid',⟨(perm.cons v).trans p.symm,?_⟩,fun ys hy => ?_⟩
        · simp only [Problem.cost,score]
        · exact Nat.add_le_add_left (minimal ys (hy.trans p).cons_inv) _
    have seed : Feasible ds xs ⟨xs,count ds⟩ :=
      ⟨.rfl,(baseline h.live (sorted.sublist h.sublist)).symm⟩
    obtain ⟨valid,feasible,_,each⟩ :=
      loop_spec h.live visit child xs (fun _ mem => mem) _ seed w ok
    have opt : Optimal ds xs (loop visit (problem.bound ds xs) xs ⟨xs,count ds⟩ w).1 := by
      refine ⟨feasible,?_⟩
      rintro (_ | ⟨v,ys⟩) p
      · have := p.length_eq
        simp [len] at this
      · exact each v (p.mem_iff.mp List.mem_cons_self) ys p
    exact ⟨valid.save h opt,opt⟩

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys := by
  obtain ⟨_,⟨perm,eq⟩,minimal⟩ := run_spec sorted _ rfl (initial h) empty_valid
  exact ⟨perm,eq,minimal⟩

/-- Charge every possible next variable for splitting every residual
root once, even if the candidate is pruned. For n variables and r roots
this costs at most n*r*3^n paired cofactor requests in total. The charge
does not depend on which prefix first populated the entry. -/
theorem cofactor_budget (h : Live roots vars) (sorted : vars.Pairwise Before) :
    let m := (run vars.length roots vars {}).2.memo
    ∃ charge : List Var → Nat,
      (∀ xs ∈ m, ∀ ds, Reachable roots vars ds xs → charge xs = xs.length * ds.length) ∧
      (m.keys.map charge).sum ≤ vars.length * roots.length * 3 ^ vars.length := by
  intro m
  have entries : ∀ xs ∈ m, ∃ ds, Reachable roots vars ds xs :=
    (run_spec sorted _ rfl (initial h) empty_valid).1.2
  let charge := fun xs => if mem : xs ∈ m then
    xs.length * (entries xs mem).choose.length else 0
  have eq (xs) (mem : xs ∈ m) (ds) (valid : Reachable roots vars ds xs) :
      charge xs = xs.length * ds.length := by
    simp only [charge,dif_pos mem,(entries xs mem).choose_spec.same_width valid]
  refine ⟨charge,eq,weighted_bound vars m (complexity roots vars).1 _ charge ?_⟩
  intro xs mem
  obtain ⟨ds,valid⟩ := entries xs mem
  rw [eq xs mem ds valid,Nat.mul_assoc]
  exact Nat.mul_le_mul valid.sublist.length_le valid.width_bound

#print axioms cofactor_budget
#print axioms Valid.save
#print axioms run_spec
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP
