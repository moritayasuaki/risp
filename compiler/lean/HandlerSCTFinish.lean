import HandlerSCTRefine

/-!
Complete an inconclusive cut with bounded depth-first search. A
k-element prefix set needs just one optimal representative. Stream
exactly the same layer again, sharing one expansion budget across all
suffixes. Once exhausted, the remaining visits do no search work.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Finish

structure State where
  dfs : Refine.State
  subsets : Nat := 0

/-- Replacing one prefix test by an earlier interchangeable suffix
test gives another subset in the same layer. -/
def redundant (ds : List BDD) (xs l r : List Var) :=
  l.any fun v => r.any fun w => xs.idxOf w < xs.idxOf v && Exchange.check ds v w

def visit (ds : List BDD) (xs : List Var) (s : Sparse.State)
    (l r : List Var) (old : State) : State :=
  let next :=
    if old.dfs.failed || redundant ds xs l r then old.dfs
    else
      let ys := Cut.key xs l
      let front := Sparse.pick ds s.table ys ys
      Refine.search ds (2^xs.length) (r.length+1) front r old.dfs
  ⟨next,old.subsets + 1⟩

def start (ds : List BDD) (xs : List Var) (s : Sparse.State) (b : Cut.Report) : State :=
  let k := min s.blocked xs.length
  Space.stream xs k (xs.length-k) (visit ds xs s) {dfs := {best := b.toChoice}}

def scan (ds : List BDD) (xs : List Var) (s : Sparse.State) (b : Cut.Report) : Refine.Report :=
  let out := (start ds xs s b).dfs
  let answer := if out.failed then none else some ⟨out.best.order,out.best.cost,0,0⟩
  ⟨answer,out.visits⟩

variable {ds : List BDD} {xs l r : List Var}

private theorem redundant_spec :
    redundant ds xs l r = true ↔
      ∃ v ∈ l, ∃ w ∈ r, xs.idxOf w < xs.idxOf v ∧ Exchange.check ds v w = true := by
  simp only [redundant,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

private theorem retained {u v : List Var} (pu : u.Perm l) (pv : v.Perm r)
    (keep : redundant ds xs u v = false) : redundant ds xs l r = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨a,ha,b,hb,lt,ok⟩ := redundant_spec.mp hit
  have bad := (redundant_spec (ds := ds) (xs := xs) (l := u) (r := v)).mpr
    ⟨a,pu.symm.subset ha,b,pv.symm.subset hb,lt,ok⟩
  simp [keep] at bad

private def weight (xs l : List Var) := (l.map (fun v => xs.idxOf v)).sum

private theorem lighter {v w : Var} (nd : l.Nodup) (hv : v ∈ l) (hw : w ∉ l)
    (lt : xs.idxOf w < xs.idxOf v) :
    weight xs (l.map (Exchange.swap v w)) < weight xs l := by
  induction l with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨absent,once⟩ := List.nodup_cons.mp nd
    obtain ⟨ne,out⟩ : w ≠ u ∧ w ∉ us := by simpa using hw
    simp only [weight,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hv with rfl|tail
    · have same : us.map (Exchange.swap v w) = us := by
        refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
        exact fun z hz => Exchange.swap_other (fun eq => absent (eq ▸ hz)) (fun eq => out (eq ▸ hz))
      rw [same,Exchange.swap_left]
      exact Nat.add_lt_add_right lt _
    · have diff : u ≠ v := by rintro rfl; exact absent tail
      rw [Exchange.swap_other diff ne.symm]
      exact Nat.add_lt_add_left (ih once tail out) _

/-- Repeatedly exchange a pair across the cut. The prefix index sum
decreases strictly and the entire order keeps exactly its old cost.
This proof never assumes that exchanges form equivalence classes. -/
theorem representative (h : Live ds xs) {l r : List Var} (perm : (l ++ r).Perm xs) :
    ∃ a b : List Var, (a ++ b).Perm xs ∧ a.length = l.length ∧
      redundant ds xs a b = false ∧ problem.cost ds (a ++ b) = problem.cost ds (l ++ r) := by
  by_cases hit : redundant ds xs l r = true
  · obtain ⟨v,hv,w,hw,lt,ok⟩ := redundant_spec.mp hit
    obtain ⟨nd,_,apart⟩ := List.nodup_append.mp (perm.symm.nodup h.once)
    have decrease := lighter nd hv (fun mem => apart w mem w hw rfl) lt
    have cost := Exchange.cost h ok perm
    have moved := (Exchange.perm v w (l ++ r) (perm.symm.nodup h.once)
      (List.mem_append.mpr (.inl hv)) (List.mem_append.mpr (.inr hw))).trans perm
    rw [List.map_append] at moved cost
    obtain ⟨a,b,good,len,keep,price⟩ := representative h moved
    exact ⟨a,b,good,len.trans (List.length_map _),keep,price.trans cost⟩
  · exact ⟨l,r,perm,rfl,Bool.eq_false_iff.mpr hit,rfl⟩
termination_by weight xs l
decreasing_by exact decrease

private theorem visit_spec (h : Live ds xs) (limit : Nat)
    (perm : (l ++ r).Perm xs) (len : l.length = min (Sparse.run ds xs limit).blocked xs.length)
    (old : State) (valid : Refine.Ready ds xs old.dfs.best old.dfs.saved) :
    let t := (visit ds xs (Sparse.run ds xs limit) l r old).dfs
    Refine.Improves ds xs old.dfs t ∧
    (t.failed = false → redundant ds xs l r = false →
      ∀ u v, u.Perm l → v.Perm r → t.best.cost ≤ problem.cost ds (u ++ v)) := by
  simp only [visit]
  split
  · rename_i skipped
    refine ⟨⟨valid,Nat.le_refl _,id⟩,?_⟩
    intro done keep
    simp [done,keep] at skipped
  have keys := Cut.key_perm h perm
  have sub : (Cut.key xs l).Sublist xs := List.filter_sublist
  obtain ⟨pp,least⟩ := Sparse.blocked_best h limit sub (keys.length_eq.symm.trans len)
  have all := ((pp.trans keys.symm).append_right r).trans perm
  obtain ⟨good,best⟩ := Refine.correct h (2^xs.length) (r.length+1) _ r all old.dfs valid
  refine ⟨good,?_⟩
  intro done _ u v pu pv
  have current := best done v pv
  have cheap := least u (pu.trans keys)
  have cap := good.valid.cap
  rw [Space.cost_append,Space.suffix_cost (h.perm perm) (pp.trans keys.symm)] at current
  rw [Space.cost_append,Space.suffix_cost (h.perm perm) pu]
  rw [Sparse.price,Sparse.capped_eq,Sparse.price,Sparse.capped_eq] at cheap
  omega

theorem scan_spec (h : Live ds xs) (limit : Nat) {b : Cut.Report}
    (valid : Cut.Valid ds xs b.toChoice) :
    let out := (start ds xs (Sparse.run ds xs limit) b).dfs
    Refine.Ready ds xs out.best out.saved ∧
      (out.failed = false → ∀ ys, ys.Perm xs → out.best.cost ≤ problem.cost ds ys) := by
  let k := min (Sparse.run ds xs limit).blocked xs.length
  have size : k ≤ xs.length := Nat.min_le_right ..
  let step := visit ds xs (Sparse.run ds xs limit)
  let init : State := {dfs := {best := b.toChoice}}
  obtain ⟨good,bound⟩ := Space.splits_spec xs k step init
    (fun a => Refine.Ready ds xs a.dfs.best a.dfs.saved)
    (fun a ys => a.dfs.failed = false → redundant ds xs (ys.take k) (ys.drop k) = false →
      a.dfs.best.cost ≤ problem.cost ds ys) ⟨valid,Suffix.empty ..⟩ (by
      intro l r perm len a ok
      obtain ⟨next,low⟩ := visit_spec h limit perm len a ok
      refine ⟨next.valid,fun _ prior done keep =>
        Nat.le_trans next.cheaper (prior (next.sticky done) keep),?_⟩
      intro u v pu pv done keep
      rw [← len,← pu.length_eq,List.take_left,List.drop_left] at keep
      exact low done (retained pu pv keep) u v pu pv)
  rw [start,(Space.stream_spec xs k _ (Nat.add_sub_of_le size) step init).1]
  refine ⟨good,?_⟩
  intro done ys p
  have all : (ys.take k ++ ys.drop k).Perm xs := by rw [List.take_append_drop]; exact p
  obtain ⟨a,b,full,len,keep,eq⟩ := representative h all
  have left : a.length = k := len.trans (List.length_take_of_le (by rwa [p.length_eq]))
  have cost := bound (a ++ b) full size done (by rw [← left,List.take_left,List.drop_left]; exact keep)
  rwa [eq,List.take_append_drop] at cost

/-- The suffix table is bounded even on a failed run. Its keys
contain only tests and each value is at most the input cost. -/
theorem cache_space (h : Live ds xs) (limit : Nat) {b : Cut.Report}
    (valid : Cut.Valid ds xs b.toChoice) :
    let t := (start ds xs (Sparse.run ds xs limit) b).dfs.saved
    let n := xs.length
    t.size ≤ n * (count ds + 1) ∧ Suffix.references t ≤ n * (n * (count ds + 1)) := by
  have safe := (scan_spec h limit valid).1.safe
  exact ⟨safe.size,safe.references_bound⟩

theorem optimal (h : Live ds xs) (limit : Nat) {b : Cut.Report} (valid : Cut.Valid ds xs b.toChoice)
    {a : Space.Result} (found : (scan ds xs (Sparse.run ds xs limit) b).answer = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  obtain ⟨good,all⟩ := scan_spec h limit valid
  simp only [scan] at found
  split at found
  · contradiction
  · rename_i passed
    cases found
    exact ⟨good.perm,good.cost,all (Bool.eq_false_iff.mpr passed),rfl,rfl⟩

private theorem count_visits {α : Type} (xs : List Var) (k : Nat)
    (step : List Var → List Var → α → α) (cost : α → Nat) (init : α)
    (inc : ∀ l r a, cost (step l r a) = cost a + 1) :
    cost (Space.splits xs k step init) = cost init + Space.choices xs.length k := by
  induction xs generalizing k step init with
  | nil =>
    cases k with
    | zero => exact inc _ _ _
    | succ => rfl
  | cons v xs ih =>
    cases k with
    | zero => exact inc _ _ _
    | succ k =>
      let left := fun l r => step (v :: l) r
      let right := fun l r => step l (v :: r)
      have first := ih k left init (fun l r => inc _ _)
      have second := ih (k+1) right (Space.splits xs k left init) (fun l r => inc _ _)
      rw [Space.splits,List.length_cons,Space.choices,second,first,Nat.add_assoc]

theorem layer_eq (ds : List BDD) (xs : List Var) (s : Sparse.State) (b : Cut.Report) :
    (start ds xs s b).subsets = (Cut.scan ds xs s).visits := by
  let k := min s.blocked xs.length
  have size : k ≤ xs.length := Nat.min_le_right ..
  rw [start,Cut.scan,(Space.stream_spec xs k _ (Nat.add_sub_of_le size) (visit ds xs s) _).1,
    (Space.stream_spec xs k _ (Nat.add_sub_of_le size) (Cut.visit ds xs s) _).1]
  rw [count_visits xs k (visit ds xs s) State.subsets _ (fun _ _ _ => rfl),
    count_visits xs k (Cut.visit ds xs s) Cut.Report.visits _ (fun _ _ _ => rfl)]

theorem layer_bound (ds : List BDD) (xs : List Var) (s : Sparse.State) (b : Cut.Report) :
    (start ds xs s b).subsets ≤ 2^xs.length := by
  rw [layer_eq]
  exact Cut.visits_bound ds xs s

theorem resources (ds : List BDD) (xs : List Var) (s : Sparse.State) (b : Cut.Report) :
    let t := start ds xs s b
    t.dfs.visits ≤ 2^xs.length ∧ t.dfs.checks ≤ xs.length*t.dfs.visits + t.subsets := by
  let k := min s.blocked xs.length
  have size : k ≤ xs.length := Nat.min_le_right ..
  rw [start,(Space.stream_spec xs k _ (Nat.add_sub_of_le size) (visit ds xs s) _).1]
  apply Space.splits_invariant xs k (visit ds xs s) _
    (fun a => a.dfs.visits ≤ 2^xs.length ∧ a.dfs.checks ≤ xs.length*a.dfs.visits + a.subsets)
  · simp
  · intro l r perm _ a prior
    obtain ⟨cap,checks⟩ := prior
    have len := perm.length_eq
    rw [List.length_append] at len
    simp only [visit]
    split
    · exact ⟨cap,by omega⟩
    · obtain ⟨le,work⟩ := Refine.search_work ds (2^xs.length) xs.length (r.length+1)
        (Sparse.pick ds s.table (Cut.key xs l) (Cut.key xs l)) r (by omega) a.dfs cap
      exact ⟨le,by omega⟩

theorem visits_bound (ds : List BDD) (xs : List Var) (s : Sparse.State) (b : Cut.Report) :
    (scan ds xs s b).visits ≤ 2^xs.length := (resources ds xs s b).1

#print axioms optimal
#print axioms representative
#print axioms layer_eq
#print axioms cache_space
#print axioms layer_bound
#print axioms visits_bound
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Finish
