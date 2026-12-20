import HandlerSCTFrontier

/-!
Subsumption keeps the weaker information. A missing arc can be
refined arbitrarily. A known arc can only acquire strictness, and
the origin must stay the same.
-/
namespace Risp.HandlerGroup.SizeChange

def subArc : Arc → Arc → Bool
  | none, _ => true
  | some (i,s), some (j,t) => i == j && (!s || t)
  | _, _ => false

/-- Graph a places fewer or equal constraints on each output of b. -/
def Sub (a b : Graph) : Prop :=
  a.src = b.src ∧ a.dst = b.dst ∧ a.arcs.isEqv b.arcs subArc = true

instance : DecidableRel Sub := fun a b => by unfold Sub; infer_instance

variable {a b c d : Graph}

theorem Sub.src (ab : Sub a b) : a.src = b.src := ab.1
theorem Sub.dst (ab : Sub a b) : a.dst = b.dst := ab.2.1

private theorem subArc_iff {i : Nat} {s : Bool} {y : Arc} :
    subArc (some (i,s)) y = true ↔
      ∃ t, y = some (i,t) ∧ (s = true → t = true) := by
  rcases y with _ | ⟨j,t⟩
  · simp [subArc]
  by_cases h : i = j <;> cases s <;> cases t <;> simp_all [subArc] <;> exact Ne.symm h

theorem Sub.refl (a : Graph) : Sub a a := by
  refine ⟨rfl,rfl,?_⟩
  induction a.arcs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.isEqv,ih,Bool.and_true]
    rcases x with _ | ⟨i,s⟩
    · rfl
    · exact subArc_iff.mpr ⟨s,rfl,id⟩

private theorem subArc_trans {x y z : Arc} (xy : subArc x y) (yz : subArc y z) :
    subArc x z := by
  rcases x with _ | ⟨i,s⟩
  · rfl
  obtain ⟨_,rfl,f⟩ := subArc_iff.mp xy
  obtain ⟨u,rfl,g⟩ := subArc_iff.mp yz
  exact subArc_iff.mpr ⟨u,rfl,g ∘ f⟩

theorem Sub.trans (ab : Sub a b) (bc : Sub b c) : Sub a c := by
  refine ⟨ab.src.trans bc.src, ab.dst.trans bc.dst, ?_⟩
  have xy := ab.2.2
  have yz := bc.2.2
  generalize a.arcs = xs, b.arcs = ys, c.arcs = zs at *
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys <;> cases zs <;> try contradiction
    simp only [List.isEqv,Bool.and_eq_true] at xy yz ⊢
    exact ⟨subArc_trans xy.1 yz.1, ih _ _ xy.2 yz.2⟩

theorem Sub.antisymm (ab : Sub a b) (ba : Sub b a) : a = b := by
  have eq : a.arcs = b.arcs := by
    have xy := ab.2.2
    have yx := ba.2.2
    generalize a.arcs = xs, b.arcs = ys at *
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [List.isEqv,Bool.and_eq_true] at xy yx
        rw [ih _ xy.2 yx.2]
        rcases x with _ | ⟨i,s⟩
        · cases y <;> first | rfl | exact False.elim (by have := yx.1; contradiction)
        obtain ⟨t,rfl,h⟩ := subArc_iff.mp xy.1
        have g := yx.1
        cases s <;> cases t <;> first | rfl | simp [subArc] at h g
  have src := ab.src
  have dst := ab.dst
  cases a; cases b; simp_all


/-- Every known arc retains its origin and any strict decrease. -/
theorem Sub.arc (ab : Sub a b) {i k : Nat} {s : Bool}
    (hit : a.arcs[i]? = some (some (k,s))) :
    ∃ t, b.arcs[i]? = some (some (k,t)) ∧ (s = true → t = true) := by
  have xy := ab.2.2
  generalize a.arcs = xs, b.arcs = ys at *
  induction xs generalizing ys i with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.isEqv,Bool.and_eq_true] at xy
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
        subst x
        obtain ⟨t,rfl,mono⟩ := subArc_iff.mp xy.1
        exact ⟨t,rfl,mono⟩
      | succ i => exact ih (i := i) ys hit xy.2

private theorem follow_sub {x y : Arc} (ab : Sub a b) (xy : subArc x y) :
    subArc (follow a.arcs x) (follow b.arcs y) := by
  rcases x with _ | ⟨i,s⟩
  · rfl
  obtain ⟨t,rfl,h⟩ := subArc_iff.mp xy
  rw [follow]
  split
  · rename_i k u hit
    obtain ⟨v,stronger,g⟩ := ab.arc hit
    rw [follow, stronger]
    refine subArc_iff.mpr ⟨v || t,rfl,?_⟩
    simp only [Bool.or_eq_true]
    exact fun w => w.imp g h
  · rfl

theorem Sub.compose (ab : Sub a b) (cd : Sub c d) :
    Sub (compose a c) (compose b d) := by
  refine ⟨ab.src,cd.dst,?_⟩
  simp only [SizeChange.compose]
  have xy := cd.2.2
  generalize c.arcs = xs, d.arcs = ys at *
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys <;> try contradiction
    simp only [List.map_cons,List.isEqv,Bool.and_eq_true] at xy ⊢
    exact ⟨follow_sub ab xy.1,ih _ xy.2⟩

private theorem bad_iff (g : Graph) :
    passes g = false ↔ g.src = g.dst ∧ g.arcs.all (Frontier.fixed g.arcs) = true := by
  rw [← Frontier.check_eq,Frontier.check]
  split <;> simp_all

/-- In a failing graph every known origin is a weak fixed point.
The same origin is therefore unchanged when precomposing a weaker
graph with the failing one. -/
private theorem absorb (ab : Sub a b) (bad : passes b = false) : compose b a = a := by
  have fixed := List.all_eq_true.mp ((bad_iff b).mp bad).2
  have eq : a.arcs.map (follow b.arcs) = a.arcs.map id := by
    apply List.map_inj_left.mpr
    rintro (_ | ⟨k,s⟩) mem
    · rfl
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,later,_⟩ := ab.arc hit
    have weak : b.arcs[k]? = some (some (k,false)) :=
      of_decide_eq_true (fixed _ (List.mem_of_getElem? later))
    simp [follow,weak]
  rw [List.map_id] at eq
  rw [compose,eq,← ab.src]

theorem Sub.square (ab : Sub a b) (bad : passes b = false) :
    Sub (SizeChange.compose a a) a := by
  have h := ab.compose (Sub.refl a)
  rw [absorb ab bad] at h
  exact h

theorem Sub.bad (ab : Sub a b) (bad : passes b = false)
    (idem : SizeChange.compose a a = a) : passes a = false := by
  obtain ⟨loop,fixed⟩ := (bad_iff b).mp bad
  have weak := ((Frontier.fixed_iff b).mp fixed).2
  rw [bad_iff,Frontier.fixed_iff]
  refine ⟨ab.src.trans (loop.trans ab.dst.symm),idem,?_⟩
  intro k strict
  obtain ⟨t,hit,g⟩ := ab.arc strict
  rw [g rfl] at hit
  exact weak k hit

#print axioms Sub.antisymm
#print axioms Sub.compose
#print axioms Sub.square
#print axioms Sub.bad
end Risp.HandlerGroup.SizeChange
