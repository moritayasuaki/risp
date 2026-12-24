import HandlerSCTWitness

/-!
When a child has only two possible owners, sharing that child requires
both decisions to select it. An owner with just one way to reach the
child then forces that test before its other active tests. Reversed
pairs of requirements rule out simultaneous sharing.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Clash

def choices (xs : List Var) (d : BDD) :=
  (xs.filter fun v => active v d).map (Witness.child d)

def owners (xs : List Var) (rs : List BDD) (c : BDD) :=
  rs.filter fun d => (choices xs d).contains c

def arcs (xs : List Var) (rs : List BDD) (c : BDD) : List (Var × Var) :=
  (owners xs rs c).flatMap fun d =>
    let tests := xs.filter fun v => active v d
    match tests.filter (fun v => Witness.child d v == c) with
    | [v] => (tests.filter fun w => w != v).map fun w => (v,w)
    | _ => []

def opposed (a b : List (Var × Var)) : Bool :=
  a.any fun e => b.contains (e.2,e.1)

variable {ds rs : List BDD} {xs ys : List Var} {d c : BDD}

theorem mem (h : Live ds ys) (p : ys.Perm xs) (hd : d ∈ Matching.paid ds ys) :
    Witness.pick ys d ∈ choices xs d := by
  obtain ⟨v,hv,on,eq,_⟩ := Witness.witness h hd
  exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨p.subset hv,on⟩,eq⟩

theorem picked (h : Live ds ys) (p : ys.Perm xs) (sub : rs ⊆ Matching.paid ds ys) (c : BDD) :
    (rs.map (Witness.pick ys)).count c =
      ((owners xs rs c).filter fun d => Witness.pick ys d == c).length := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,owners,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro d hd
  by_cases eq : Witness.pick ys d = c
  · have found := mem h p (sub hd)
    simp [← eq,found]
  · simp [eq]

theorem count_le (h : Live ds ys) (p : ys.Perm xs) (sub : rs ⊆ Matching.paid ds ys) (c : BDD) :
    (rs.map (Witness.pick ys)).count c ≤ (owners xs rs c).length := by
  rw [picked h p sub]
  exact List.length_filter_le ..

theorem forced (h : Live ds ys) (p : ys.Perm xs) (sub : rs ⊆ Matching.paid ds ys)
    (limit : (owners xs rs c).length ≤ 2) (dup : 2 ≤ (rs.map (Witness.pick ys)).count c) :
    ∀ a ∈ arcs xs rs c, ys.idxOf a.1 < ys.idxOf a.2 := by
  intro a ha
  obtain ⟨d,hd,edge⟩ := List.mem_flatMap.mp ha
  have actual : Witness.pick ys d = c := by
    apply Classical.byContradiction
    intro ne
    rw [picked h p sub] at dup
    have less : ((owners xs rs c).filter fun e => Witness.pick ys e == c).length <
        (owners xs rs c).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨d,hd,by simp [ne]⟩
    omega
  obtain ⟨v,hv,on,eq,first⟩ := Witness.witness h (sub (List.mem_filter.mp hd).1)
  have hit : v ∈ (xs.filter fun x => active x d).filter (fun x => Witness.child d x == c) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨p.subset hv,on⟩,beq_iff_eq.mpr (eq.trans actual)⟩
  dsimp only at edge
  split at edge
  · rename_i u unique
    rw [unique] at hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp edge
    obtain ⟨hw,ne⟩ := List.mem_filter.mp hw
    obtain ⟨hw,act⟩ := List.mem_filter.mp hw
    exact first w (p.symm.subset hw) act (by simpa using ne)
  · contradiction

theorem conflict {a b : List (Var × Var)} (hit : opposed a b = true)
    (ha : ∀ e ∈ a, ys.idxOf e.1 < ys.idxOf e.2)
    (hb : ∀ e ∈ b, ys.idxOf e.1 < ys.idxOf e.2) : False := by
  obtain ⟨e,ea,eb⟩ := List.any_eq_true.mp hit
  exact Nat.lt_asymm (ha e ea) (hb (e.2,e.1) (List.contains_iff_mem.mp eb))

theorem choices_length (xs : List Var) (d : BDD) : (choices xs d).length ≤ xs.length := by
  rw [choices,List.length_map]
  exact List.length_filter_le ..

theorem owners_length (xs : List Var) (rs : List BDD) (c : BDD) :
    (owners xs rs c).length ≤ rs.length :=
  List.length_filter_le ..

/-- Each owner contributes at most one strict comparison per other
test. This also bounds the list generated for an unsuccessful check. -/
theorem arcs_length (xs : List Var) (rs : List BDD) (c : BDD) :
    (arcs xs rs c).length ≤ rs.length * xs.length := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right xs.length (owners_length xs rs c))
  unfold arcs
  generalize owners xs rs c = ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    apply Nat.add_le_add _ ih
    dsimp only
    split
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (List.length_filter_le ..)
    · exact Nat.zero_le _

#print axioms mem
#print axioms count_le
#print axioms forced
#print axioms conflict
#print axioms arcs_length
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Clash
