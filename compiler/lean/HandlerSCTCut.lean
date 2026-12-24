import HandlerSCTSparseSpace

/-!
When the sparse table fills at size k, every key of size k−1 is still
solved. Stream one layer of the subset lattice. Reconstruct an optimal
capped order for each k-set, try every possible next test and charge at
least one decision for each remaining test. A matching full order
certifies a global minimum. Never cache the overflowing layer.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Cut

open Sparse

structure Choice where
  order : List Var
  cost : Nat
  lower : Nat
  deriving Repr

structure Report extends Choice where
  visits : Nat

def trial (ds : List BDD) (front rest : List Var) (a : Choice) : Choice :=
  let bound := price ds front + rest.length
  if a.cost ≤ bound then a
  else
    let ys := front ++ rest
    let c := price ds ys
    let lo := min a.lower bound
    if c < a.cost then ⟨ys,c,lo⟩ else {a with lower := lo}

def extendAll (ds : List BDD) (p r : List Var) : List Var → Choice → Choice
  | [], a => a
  | v :: vs, a => extendAll ds p r vs (trial ds (p ++ [v]) (r.erase v) a)

def key (xs l : List Var) := xs.filter (fun v => l.contains v)

def visit (ds : List BDD) (xs : List Var) (s : Sparse.State)
    (l r : List Var) (a : Report) : Report :=
  let ys := key xs l
  let p := Sparse.pick ds s.table ys ys
  let best := if r.isEmpty then trial ds p [] a.toChoice
              else extendAll ds p r r a.toChoice
  ⟨best,a.visits + 1⟩

def scan (ds : List BDD) (xs : List Var) (s : Sparse.State) : Report :=
  let k := min s.blocked xs.length
  let m := count ds
  Space.stream xs k (xs.length - k) (visit ds xs s) ⟨⟨xs,m,m⟩,0⟩

def solve (a : Report) : Option Space.Result :=
  if a.cost = a.lower then some ⟨a.order,a.cost,0,0⟩ else none

variable {ds : List BDD} {xs l r p : List Var} {a : Choice}

structure Valid (ds : List BDD) (xs : List Var) (a : Choice) : Prop where
  perm : a.order.Perm xs
  cost : a.cost = problem.cost ds a.order
  cap : a.cost ≤ count ds
  lower : a.lower ≤ a.cost

private theorem trial_spec (ok : Valid ds xs a) (perm : (p ++ r).Perm xs) (h : Live ds xs) :
    let b := trial ds p r a
    Valid ds xs b ∧ b.lower ≤ a.lower ∧ b.lower ≤ price ds p + r.length := by
  have lb := (Space.finish_live (h.perm perm)).lower
  have add := Space.cost_append ds p r
  simp only [trial,price,capped_eq]
  obtain ⟨order,value,cap,lo⟩ := ok
  split
  · exact ⟨⟨order,value,cap,lo⟩,Nat.le_refl _,by omega⟩
  split
  · exact ⟨⟨perm,by simp only; omega,by simp only; omega,by simp only; omega⟩,
      Nat.min_le_left ..,Nat.min_le_right ..⟩
  · exact ⟨⟨order,value,cap,by simp only; omega⟩,Nat.min_le_left ..,Nat.min_le_right ..⟩

private theorem extend_spec (h : Live ds xs) (ok : Valid ds xs a)
    (perm : (p ++ r).Perm xs) (vs : List Var) (incl : vs ⊆ r) :
    let b := extendAll ds p r vs a
    Valid ds xs b ∧ b.lower ≤ a.lower ∧
      ∀ v ∈ vs, b.lower ≤ price ds (p ++ [v]) + (r.erase v).length := by
  induction vs generalizing a with
  | nil => exact ⟨ok,Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    have next : ((p ++ [v]) ++ r.erase v).Perm xs := by
      rw [List.append_assoc]
      exact ((List.perm_cons_erase (incl List.mem_cons_self)).symm.append_left p).trans perm
    obtain ⟨valid,le,head⟩ := trial_spec ok next h
    obtain ⟨good,smaller,tail⟩ := ih valid (fun _ hm => incl (List.mem_cons_of_mem _ hm))
    refine ⟨good,Nat.le_trans smaller le,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact Nat.le_trans smaller head
    · exact tail _ mem

theorem key_perm (h : Live ds xs) (perm : (l ++ r).Perm xs) :
    l.Perm (key xs l) := by
  let test := fun v => l.contains v
  have keep : l.filter test = l := List.filter_eq_self.mpr fun v hv => List.contains_iff_mem.mpr hv
  have skip : r.filter test = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv mem
    exact (List.nodup_append.mp (perm.symm.nodup h.once)).2.2 v
      (List.contains_iff_mem.mp mem) v hv rfl
  have eq := perm.filter test
  rwa [List.filter_append,keep,skip,List.append_nil] at eq

private theorem visit_spec (h : Live ds xs) (limit : Nat)
    (perm : (l ++ r).Perm xs) (len : l.length = min (Sparse.run ds xs limit).blocked xs.length)
    (old : Report) (ok : Valid ds xs old.toChoice) :
    let b := visit ds xs (Sparse.run ds xs limit) l r old
    Valid ds xs b.toChoice ∧ b.lower ≤ old.lower ∧
      ∀ u v, u.Perm l → v.Perm r → b.lower ≤ problem.cost ds (u ++ v) := by
  have keys := key_perm h perm
  have sub : (key xs l).Sublist xs := List.filter_sublist
  obtain ⟨pp,least⟩ := blocked_best h limit sub (keys.length_eq.symm.trans len)
  have all := (pp.trans keys.symm).append_right r |>.trans perm
  cases r with
  | nil =>
    obtain ⟨good,le,low⟩ := trial_spec ok all h
    refine ⟨good,le,?_⟩
    intro u v pu pv
    rw [List.perm_nil.mp pv,List.append_nil]
    have small := least u (pu.trans keys)
    simp only [List.length_nil,Nat.add_zero] at low
    exact Nat.le_trans low (Nat.le_trans small (by rw [price,capped_eq]; exact Nat.min_le_right ..))
  | cons w ws =>
    obtain ⟨good,le,low⟩ := extend_spec h ok all (w :: ws) (fun _ hm => hm)
    refine ⟨good,le,?_⟩
    intro u v pu pv
    cases v with
    | nil => simp at pv
    | cons z zs =>
      have mem := pv.subset List.mem_cons_self
      have endLen := (pv.trans (List.perm_cons_erase mem)).cons_inv.length_eq
      have full := h.perm ((pu.append pv).trans perm)
      have extra := Sparse.extend h sub ⟨pp,least⟩ (pu.trans keys) z
      have bound := low z mem
      rw [← endLen] at bound
      rw [show u ++ z :: zs = (u ++ [z]) ++ zs by simp] at full ⊢
      have tail := (Space.finish_live full).lower
      rw [Space.cost_append]
      have cheap : price ds (u ++ [z]) ≤ problem.cost ds (u ++ [z]) := by
        rw [price,capped_eq]
        exact Nat.min_le_right ..
      exact Nat.le_trans bound (Nat.add_le_add (Nat.le_trans extra cheap) tail)

theorem scan_spec (h : Live ds xs) (sorted : xs.Pairwise Before) (limit : Nat) :
    let b := scan ds xs (Sparse.run ds xs limit)
    Valid ds xs b.toChoice ∧ ∀ ys, ys.Perm xs → b.lower ≤ problem.cost ds ys := by
  let k := min (Sparse.run ds xs limit).blocked xs.length
  have size : k ≤ xs.length := Nat.min_le_right ..
  let step := visit ds xs (Sparse.run ds xs limit)
  let start : Report := ⟨⟨xs,count ds,count ds⟩,0⟩
  obtain ⟨good,bound⟩ := Space.splits_spec xs k step start
    (fun a => Valid ds xs a.toChoice) (fun a ys => a.lower ≤ problem.cost ds ys)
    ⟨.rfl,(baseline h sorted).symm,Nat.le_refl _,Nat.le_refl _⟩ (by
      intro l r perm len a ok
      obtain ⟨next,le,low⟩ := visit_spec h limit perm len a ok
      exact ⟨next,fun ys prior => Nat.le_trans le prior,low⟩)
  rw [scan,(Space.stream_spec xs k _ (Nat.add_sub_of_le size) step start).1]
  exact ⟨good,fun ys p => bound ys p size⟩

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) (limit : Nat)
    {result : Space.Result} (found : solve (scan ds xs (Sparse.run ds xs limit)) = some result) :
    result.order.Perm xs ∧ result.cost = problem.cost ds result.order ∧
      (∀ ys, ys.Perm xs → result.cost ≤ problem.cost ds ys) ∧
      result.work = 0 ∧ result.peak = 0 := by
  obtain ⟨valid,low⟩ := scan_spec h sorted limit
  unfold solve at found
  split at found
  · rename_i eq
    cases found
    exact ⟨valid.perm,valid.cost,fun ys p => Nat.le_trans (Nat.le_of_eq eq) (low ys p),rfl,rfl⟩
  · contradiction

theorem visits_bound (ds : List BDD) (xs : List Var) (s : Sparse.State) :
    (scan ds xs s).visits ≤ 2^xs.length := by
  let k := min s.blocked xs.length
  have size : k ≤ xs.length := Nat.min_le_right ..
  let start : Report := ⟨⟨xs,count ds,count ds⟩,0⟩
  have le := Space.splits_bound xs k (visit ds xs s) start Report.visits 1
    (fun _ _ _ _ _ => Nat.le_refl _)
  rw [scan,(Space.stream_spec xs k _ (Nat.add_sub_of_le size) (visit ds xs s) start).1]
  simpa [start] using le

private theorem last_trial (p : List Var) (eq : a.cost = a.lower) :
    (trial ds p [] a).cost = (trial ds p [] a).lower := by
  simp only [trial,List.append_nil,List.length_nil,Nat.add_zero]
  split
  · exact eq
  split
  · simp only
    omega
  · omega

/-- If all but at most one test fit in the reconstructed prefix,
every bound is exact. No further search is necessary, even when the
storage budget is zero and the optimal order is unrelated to the input. -/
theorem late (ds : List BDD) (xs : List Var) (s : Sparse.State)
    (near : xs.length ≤ s.blocked + 1) :
    (solve (scan ds xs s)).isSome = true := by
  let k := min s.blocked xs.length
  let start : Report := ⟨⟨xs,count ds,count ds⟩,0⟩
  have size : k ≤ xs.length := Nat.min_le_right ..
  have eq := Space.splits_invariant xs k (visit ds xs s) start
    (fun a => a.cost = a.lower) rfl (by
      intro l r perm len a old
      have len' := perm.length_eq
      rw [List.length_append,len] at len'
      have short : r.length ≤ 1 := by unfold k at *; omega
      cases r with
      | nil => exact last_trial _ old
      | cons v vs =>
        have empty : vs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at short; omega)
        subst vs
        simpa only [visit,List.isEmpty_cons,Bool.false_eq_true,if_false,extendAll,
          List.erase_cons_head] using
          (last_trial (ds := ds) (a := a.toChoice)
            (Sparse.pick ds s.table (key xs l) (key xs l) ++ [v]) old))
  rw [scan,(Space.stream_spec xs k _ (Nat.add_sub_of_le size) (visit ds xs s) start).1]
  simp only [solve,if_pos eq,Option.isSome_some]

#print axioms late
#print axioms scan_spec
#print axioms optimal
#print axioms visits_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Cut
