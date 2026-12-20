import HandlerSCTGraph

/-!
Reduced ordered binary decision diagrams. Each variable asks whether
an output position permits a particular size-change arc. Order by slot,
then arc, so all alternatives for one argument are adjacent.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

abbrev Var := Nat × Arc

private def code : Arc → Nat
  | none => 0
  | some (i,false) => 2*i+1
  | some (i,true) => 2*i+2

def Before (x y : Var) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ code x.2 < code y.2

instance : DecidableRel Before := fun _ _ => by unfold Before; infer_instance

theorem Before.trans {x y z : Var} (h : Before x y) (k : Before y z) : Before x z := by
  unfold Before at *
  omega

theorem Before.asymm {x y : Var} (h : Before x y) : ¬ Before y x := by
  unfold Before at *
  omega

private theorem code_inj {a b : Arc} (h : code a = code b) : a = b := by
  rcases a with _ | ⟨i,_|_⟩ <;> rcases b with _ | ⟨j,_|_⟩ <;> simp [code] at * <;> omega

theorem trichotomy (x y : Var) : Before x y ∨ x = y ∨ Before y x := by
  unfold Before
  by_cases h : code x.2 = code y.2
  · by_cases e : x.1 = y.1
    · exact .inr (.inl (Prod.ext e (code_inj h)))
    · omega
  · omega

inductive BDD where
  | leaf (b : Bool)
  | node (v : Var) (lo hi : BDD) (stamp : UInt64)
  deriving Repr

/-- Pointer identity shortcuts shared subtrees. Hash collisions still
require structural comparison of both branches. -/
private def same : (a b : BDD) → Decidable (a = b)
  | .leaf a, .leaf b => decidable_of_iff (a = b) (by simp)
  | .leaf _, .node .. | .node .., .leaf _ => .isFalse (by intro h; contradiction)
  | .node v l r s, .node w x y t => withPtrEqDecEq _ _ fun _ =>
    if he : s = t then
      if hv : v = w then
        match same l x with
        | .isFalse ne => .isFalse (fun h => ne (BDD.node.inj h).2.1)
        | .isTrue el =>
          match same r y with
          | .isFalse ne => .isFalse (fun h => ne (BDD.node.inj h).2.2.1)
          | .isTrue er => .isTrue (by rw [hv,el,er,he])
      else .isFalse (fun h => hv (BDD.node.inj h).1)
    else .isFalse (fun h => he (BDD.node.inj h).2.2.2)

instance : DecidableEq BDD := same

instance : Hashable BDD where
  hash
    | .leaf b => hash b
    | .node _ _ _ stamp => stamp

def nodeHash (v : Var) (lo hi : BDD) : UInt64 :=
  mixHash (hash v) (mixHash (hash lo) (hash hi))

def eval : BDD → (Var → Bool) → Bool
  | .leaf b, _ => b
  | .node v l r _, f => if f v then eval r f else eval l f

def After (v : Var) : BDD → Prop
  | .leaf _ => True
  | .node w _ _ _ => Before v w

def Reduced : BDD → Prop
  | .leaf _ => True
  | .node v l r stamp =>
    stamp = nodeHash v l r ∧ l ≠ r ∧ After v l ∧ After v r ∧ Reduced l ∧ Reduced r

def mk (v : Var) (lo hi : BDD) : BDD :=
  if lo = hi then lo else .node v lo hi (nodeHash v lo hi)

theorem eval_mk (v lo hi f) :
    eval (mk v lo hi) f = if f v then eval hi f else eval lo f := by
  unfold mk
  split
  · rename_i eq
    simp [eq]
  · rfl

theorem mk_reduced {v lo hi} (rl : Reduced lo) (rh : Reduced hi)
    (al : After v lo) (ah : After v hi) : Reduced (mk v lo hi) := by
  unfold mk
  split
  · exact rl
  · exact ⟨rfl,by assumption,al,ah,rl,rh⟩

theorem after_mk {u v lo hi} (uv : Before u v) (al : After v lo) (_ah : After v hi) :
    After u (mk v lo hi) := by
  unfold mk
  split
  · cases lo with
    | leaf => trivial
    | node => exact uv.trans al
  · exact uv

def assign (f : Var → Bool) (v : Var) (value : Bool) :=
  fun w => if w = v then value else f w

/-- Subtrees only inspect variables strictly later than their parent. -/
private theorem unchanged {d : BDD} {v : Var} (rd : Reduced d) (av : After v d)
    (f : Var → Bool) (b : Bool) : eval d (assign f v b) = eval d f := by
  induction d with
  | leaf => rfl
  | node w l r s il ir =>
    obtain ⟨_,_,al,ar,rl,rr⟩ := rd
    have vw : Before v w := av
    have ne : w ≠ v := by
      rintro rfl
      exact vw.asymm vw
    have left : After v l := by
      cases l with
      | leaf => trivial
      | node => exact vw.trans al
    have right : After v r := by
      cases r with
      | leaf => trivial
      | node => exact vw.trans ar
    rw [eval,eval,il rl left,ir rr right]
    simp [assign,ne]

theorem pick {v l r stamp} (rd : Reduced (.node v l r stamp))
    (f : Var → Bool) (b : Bool) :
    eval (.node v l r stamp) (assign f v b) = if b then eval r f else eval l f := by
  obtain ⟨_,_,al,ar,rl,rr⟩ := rd
  rw [eval,unchanged rl al,unchanged rr ar]
  simp [assign]

private theorem redundant {v l r stamp d} (rn : Reduced (.node v l r stamp)) (rd : Reduced d)
    (ad : After v d) (h : ∀ f, eval (.node v l r stamp) f = eval d f) (f : Var → Bool) :
    eval l f = eval r f := by
  have low := h (assign f v false)
  have high := h (assign f v true)
  rw [pick rn,unchanged rd ad] at low high
  exact low.trans high.symm

/-- Under a fixed order every Boolean function has at most one
reduced diagram. The first variable cannot be skipped by a distinct
representation, as both cofactors would then coincide. -/
theorem canonical {a b : BDD} (ra : Reduced a) (rb : Reduced b)
    (h : ∀ f, eval a f = eval b f) : a = b := by
  match a, b with
  | .leaf x, .leaf y => exact congrArg BDD.leaf (show x = y from h (fun _ => false))
  | .node v l r s, .leaf _ =>
    exact False.elim (ra.2.1 (canonical ra.2.2.2.2.1 ra.2.2.2.2.2
      (redundant ra rb trivial h)))
  | .leaf _, .node v l r s =>
    exact False.elim (rb.2.1 (canonical rb.2.2.2.2.1 rb.2.2.2.2.2
      (redundant rb ra trivial (fun f => (h f).symm))))
  | .node v l r s, .node w x y t =>
    rcases trichotomy v w with vw | rfl | wv
    · exact False.elim (ra.2.1 (canonical ra.2.2.2.2.1 ra.2.2.2.2.2
        (redundant ra rb vw h)))
    · have branch (f : Var → Bool) (b : Bool) := h (assign f v b)
      have left (f) : eval l f = eval x f := by
        have hit := branch f false
        rw [pick ra,pick rb] at hit
        exact hit
      have right (f) : eval r f = eval y f := by
        have hit := branch f true
        rw [pick ra,pick rb] at hit
        exact hit
      obtain ⟨hs,_,_,_,rl,rr⟩ := ra
      obtain ⟨ht,_,_,_,rx,ry⟩ := rb
      rw [hs,ht,canonical rl rx left,canonical rr ry right]
    · exact False.elim (rb.2.1 (canonical rb.2.2.2.2.1 rb.2.2.2.2.2
        (redundant rb ra wv (fun f => (h f).symm))))
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf; all_goals omega

#print axioms canonical
end Risp.HandlerGroup.SizeChange.ROBDD
