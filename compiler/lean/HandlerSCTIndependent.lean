import HandlerSCTDivideSound

/-!
Roots with disjoint supports can be ordered independently. A test only
changes the roots on its side of the split. Even if both sides reach the
same terminal, that shared terminal contributes no decision nodes.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent

structure Split (ds as bs : List BDD) (p : Var → Bool) : Prop where
  nd : ds.Nodup
  ndA : as.Nodup
  ndB : bs.Nodup
  cover : ∀ d, d ∈ ds ↔ d ∈ as ∨ d ∈ bs
  redA : ∀ d ∈ as, Reduced d
  redB : ∀ d ∈ bs, Reduced d
  left : ∀ d ∈ as, ∀ v, Depends d v → p v = true
  right : ∀ d ∈ bs, ∀ v, Depends d v → p v = false

variable {ds as bs : List BDD} {p : Var → Bool} {xs : List Var} {v : Var}

private theorem Split.swap (h : Split ds as bs p) :
    Split ds bs as (fun v => !p v) :=
  ⟨h.nd,h.ndB,h.ndA,fun d => (h.cover d).trans or_comm,h.redB,h.redA,
    fun d hd v dep => by simp [h.right d hd v dep],
    fun d hd v dep => by simp [h.left d hd v dep]⟩

private theorem Split.live_left (h : Split ds as bs p) (ok : Live ds xs) :
    Live as (xs.filter p) := by
  refine ⟨h.ndA,h.redA,ok.once.filter _,fun v => ?_⟩
  rw [List.mem_filter,ok.support]
  constructor
  · rintro ⟨⟨d,hd,dep⟩,on⟩
    refine ⟨d,((h.cover d).mp hd).resolve_right ?_,dep⟩
    intro hb
    exact Bool.noConfusion (on.symm.trans (h.right d hb v dep))
  · rintro ⟨d,hd,dep⟩
    exact ⟨⟨d,(h.cover d).mpr (.inl hd),dep⟩,h.left d hd v dep⟩

theorem Split.live (h : Split ds as bs p) (ok : Live ds xs) :
    Live as (xs.filter p) ∧ Live bs (xs.filter (fun v => !p v)) :=
  ⟨h.live_left ok,h.swap.live_left ok⟩

private theorem Split.off (h : Split ds as bs p) (on : p v = true) :
    ∀ d ∈ bs, active v d = false := by
  intro d hd
  apply Bool.eq_false_iff.mpr
  intro act
  have dep := (depends_iff (h.redB d hd) v).mpr (of_decide_eq_true act)
  exact Bool.noConfusion (on.symm.trans (h.right d hd v dep))

private theorem Split.charge (h : Split ds as bs p) (on : p v = true) :
    (ds.filter (active v)).length = (as.filter (active v)).length := by
  apply Nat.le_antisymm
  · apply size_le (h.nd.filter _)
    intro d hd
    obtain ⟨mem,act⟩ := List.mem_filter.mp hd
    refine List.mem_filter.mpr ⟨((h.cover d).mp mem).resolve_right ?_,act⟩
    exact fun hb => Bool.noConfusion (act.symm.trans (h.off on d hb))
  · apply size_le (h.ndA.filter _)
    intro d hd
    obtain ⟨mem,act⟩ := List.mem_filter.mp hd
    exact List.mem_filter.mpr ⟨(h.cover d).mpr (.inl mem),act⟩

/-- The other side survives unmodified, including any shared leaves. -/
private theorem Split.step (h : Split ds as bs p) (on : p v = true) :
    Split (advance ds v) (advance as v) bs p := by
  have red : ∀ d ∈ ds, Reduced d := fun d hd =>
    ((h.cover d).mp hd).elim (h.redA d) (h.redB d)
  have fixed (d) (hd : d ∈ bs) := cofactor_inactive (h.redB d hd) (h.off on d hd)
  refine ⟨unique_list _,unique_list _,h.ndB,?_,?_,h.redB,?_,h.right⟩
  · intro e
    rw [mem_advance red,mem_advance h.redA]
    constructor
    · rintro ⟨d,hd,b,rfl⟩
      rcases (h.cover d).mp hd with ha | hb
      · exact .inl ⟨d,ha,b,rfl⟩
      · exact .inr (by rwa [fixed d hb])
    · rintro (⟨d,hd,b,rfl⟩ | hb)
      · exact ⟨d,(h.cover d).mpr (.inl hd),b,rfl⟩
      · exact ⟨e,(h.cover e).mpr (.inr hb),false,(fixed e hb false).symm⟩
  · intro e he
    obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.redA).mp he
    exact cofactor_reduced v b (h.redA d hd)
  · intro e he w dep
    obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.redA).mp he
    exact h.left d hd w (depends_cofactor (h.redA d hd) v b w dep).2

/-- Interleaving the two orders never changes the total charge. This
also holds for prefixes and for lists containing repeated tests. -/
theorem Split.cost (h : Split ds as bs p) (xs : List Var) :
    problem.cost ds xs = problem.cost as (xs.filter p) +
      problem.cost bs (xs.filter (fun v => !p v)) := by
  induction xs generalizing ds as bs with
  | nil => rfl
  | cons v xs ih =>
    cases on : p v
    · have other : (!p v) = true := by simp [on]
      have next : Split (advance ds v) as (advance bs v) p := by
        simpa only [Bool.not_not] using (h.swap.step other).swap
      simp only [List.filter_cons,on,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        Problem.cost,problem_step,h.swap.charge other,ih next]
      omega
    · simp only [List.filter_cons,on,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        Problem.cost,problem_step,h.charge on,ih (h.step on)]
      omega

#print axioms Split.live
#print axioms Split.cost
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent
