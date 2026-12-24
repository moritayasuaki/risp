import HandlerSCTFallback

/-!
A separate decision on a fresh variable makes the overall forest
disconnected. The component containing the first variable reaches
the balanced solver whenever its structural check is inconclusive.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

private theorem left_filter (ds : List BDD) (xs : List Var) :
    (Independent.partition ds xs).left =
      ds.filter (fun d => (support [d]).any (Independent.partition ds xs).pick) := by
  simp only [Independent.partition,List.partition_eq_filter_filter]
  change ((ds.map fun d => (d,support [d])).filter _).map Prod.fst = _
  simp only [List.filter_map,List.map_map,Function.comp_def,List.map_id']

variable {ds : List BDD} {xs : List Var} {z : Var} {d : BDD}

private theorem component {es : List BDD} (h : Live es (xs ++ [z]))
    (p : es.Perm (.leaf false :: (ds ++ [d]))) (nonempty : xs ≠ [])
    (all : ∀ a ∈ ds, ∀ v, Depends a v → v ∈ xs)
    (wide : ∃ a ∈ ds, ∀ v ∈ xs, Depends a v)
    (sep : ∀ v, Depends d v ↔ v = z) :
    let p := (Independent.partition es (xs ++ [z])).pick
    (∀ v ∈ xs, p v = true) ∧ p z = false := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨seed,closed⟩ := Independent.partition_component (xs := xs ++ [z]) (x := x) h
    have avoid : z ∉ x :: xs := fun mem =>
      (List.nodup_append.mp h.once).2.2 z mem z List.mem_cons_self rfl
    constructor
    · obtain ⟨a,ha,deps⟩ := wide
      have split := Independent.partition_ok h
      have mem := p.symm.subset (List.mem_cons_of_mem _ (List.mem_append_left [d] ha))
      rcases (split.cover a).mp mem with left | right
      · exact fun v hv => split.left a left v (deps v hv)
      · have off := split.right a right x (deps x List.mem_cons_self)
        exact Bool.noConfusion (seed.symm.trans off)
    · apply Bool.eq_false_iff.mpr
      intro hit
      refine avoid (closed (· ∈ x :: xs) List.mem_cons_self ?_ z hit)
      intro a ha u v hu hv mem
      rcases List.mem_cons.mp (p.subset ha) with rfl | root
      · obtain ⟨_,ne⟩ := hu
        exact (ne rfl).elim
      rcases List.mem_append.mp root with hd | hd
      · exact all a hd v hv
      · obtain rfl := List.mem_singleton.mp hd
        exact ((sep v).mp hv).trans ((sep u).mp hu).symm ▸ mem

/-- Table enumeration can permute the roots and includes a missing-key
terminal. Filtering preserves a permutation of the nontrivial component.
Only structural certificates are tried before its balanced search. -/
theorem isolated {es : List BDD} (h : Live es (xs ++ [z]))
    (p : es.Perm (.leaf false :: (ds ++ [d]))) (nonempty : xs ≠ [])
    (all : ∀ a ∈ ds, ∀ v, Depends a v → v ∈ xs)
    (wide : ∃ a ∈ ds, ∀ v ∈ xs, Depends a v)
    (touch : ∀ a ∈ ds, ∃ v ∈ xs, Depends a v)
    (sep : ∀ v, Depends d v ↔ v = z) :
    ∃ ls : List BDD, ls.Perm ds ∧ (Adaptive.shortcut ls xs = none →
      (Space.solve ls xs).work ≤ (Adaptive.solve es (xs ++ [z])).work) := by
  let part := Independent.partition es (xs ++ [z])
  obtain ⟨on,off⟩ := component h p nonempty all wide sep
  have away : Adaptive.connected es (xs ++ [z]) = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    have last := List.all_eq_true.mp same z (by simp)
    exact Bool.noConfusion (last.symm.trans off)
  have main : (xs ++ [z]).filter part.pick = xs := by
    have fixed : xs.filter part.pick = xs := List.filter_eq_self.mpr on
    change part.pick z = false at off
    simp [List.filter_append,fixed,off]
  have rest : (xs ++ [z]).filter (fun v => !part.pick v) = [z] := by
    have fixed : xs.filter (fun v => !part.pick v) = [] :=
      List.filter_eq_nil_iff.mpr (fun v hv => by simp [part,on v hv])
    change part.pick z = false at off
    simp [List.filter_append,fixed,off]
  have left : part.left.Perm ds := by
    let pred := fun a => (support [a]).any part.pick
    have fixed : ds.filter pred = ds := by
      apply List.filter_eq_self.mpr
      intro a ha
      obtain ⟨v,hv,dep⟩ := touch a ha
      have red := h.red a (p.symm.subset (List.mem_cons_of_mem _ (List.mem_append_left [d] ha)))
      exact List.any_eq_true.mpr ⟨v,(support_iff (ds := [a]) (by simpa using red) v).mpr
        ⟨a,List.mem_cons_self,dep⟩,on v hv⟩
    have rejected : pred d = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨v,hv,seen⟩ := List.any_eq_true.mp hit
      have red := h.red d (p.symm.subset (by simp))
      obtain ⟨a,ha,dep⟩ := (support_iff (ds := [d]) (by simpa using red) v).mp hv
      obtain rfl := List.mem_singleton.mp ha
      obtain rfl := (sep v).mp dep
      exact Bool.noConfusion (seen.symm.trans off)
    have missing : pred (.leaf false) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨v,hv,_⟩ := List.any_eq_true.mp hit
      obtain ⟨a,ha,dep⟩ := (support_iff (ds := [.leaf false]) (by simp [Reduced]) v).mp hv
      obtain rfl := List.mem_singleton.mp ha
      obtain ⟨_,ne⟩ := dep
      exact (ne rfl).elim
    rw [show part.left = es.filter pred from left_filter ..]
    simpa [List.filter_append,fixed,rejected,missing] using p.filter pred
  refine ⟨part.left,left,?_⟩
  intro miss
  have failure : (Adaptive.attempt es (xs ++ [z])).answer = none := by
    simp [Adaptive.attempt,Adaptive.initial,away]
  simp only [Adaptive.solve,failure]
  change _ ≤ (Independent.solve es (xs ++ [z])).work
  have n : (xs ++ [z]).length = xs.length + 1 := by simp
  have cert : Independent.certificate true part.left xs = none := by
    unfold Independent.certificate
    split <;> first | exact miss | rfl
  rw [Independent.solve,n,Independent.run]
  rw [main,rest,if_neg (by simp [nonempty])]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  change (Space.solve part.left xs).work ≤ (Independent.single true part.left xs).work
  simp [Independent.single,cert]

#print axioms isolated
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
