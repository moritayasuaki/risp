import HandlerSCTApply
import HandlerSCTRootBDD

/-!
Simultaneous substitution of Boolean functions for BDD variables.
A substitution can reorder variables, identify them, or make them
constant. Rebuilding with Apply restores the order in all three cases.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

structure Replacement where
  test : Var → Bool → BDD
  value : (Var → Bool) → Var → Bool
  reduced : ∀ x b, Reduced (test x b)
  truth : ∀ x b f, eval (test x b) f = (value f x == b)

def rename (a : Graph) : Replacement where
  test x b := mk (x.1,follow a.arcs x.2) (.leaf (!b)) (.leaf b)
  value f x := f (x.1,follow a.arcs x.2)
  reduced _ _ := mk_reduced trivial trivial trivial trivial
  truth x b f := by
    rw [eval_mk]
    cases b <;> cases f (x.1,follow a.arcs x.2) <;> rfl

def roots (n : Nat) : Replacement where
  test := rootTest n
  value f x := allowed n (fun i => f (i,none)) x.1 x.2
  reduced := rootTest_reduced n
  truth := rootTest_eval n

private def select (r : Replacement) (x : Var) (lo hi : BDD) (m : Manager) :=
  let l := combine true (r.test x false) lo m
  let h := combine true (r.test x true) hi l.2
  combine false l.1 h.1 h.2

private theorem select_spec (r : Replacement) (x : Var) {lo hi : BDD} {m : Manager}
    (rl : Reduced lo) (rh : Reduced hi) (h : Good m) :
    Good (select r x lo hi m).2 ∧ Reduced (select r x lo hi m).1 ∧
    ∀ f, eval (select r x lo hi m).1 f =
      if r.value f x then eval hi f else eval lo f := by
  obtain ⟨ml,l,el⟩ := combine_spec true (r.reduced x false) rl h
  obtain ⟨mh,u,eu⟩ := combine_spec true (r.reduced x true) rh ml
  obtain ⟨ok,red,truth⟩ := combine_spec false l u mh
  refine ⟨ok,red,fun f => ?_⟩
  simp only [select,truth,eu,el,r.truth]
  cases r.value f x <;> simp

private abbrev Cache := Std.HashMap BDD BDD

/-- Each original node is transformed at most once per substitution.
The local cache is separate from the manager's shared Apply table. -/
private def visit (r : Replacement) (d : BDD) (m : Manager) (cache : Cache) :
    BDD × Manager × Cache :=
  match d with
  | .leaf b => (.leaf b,m,cache)
  | .node x lo hi _ =>
    match cache[d]? with
    | some u => (u,m,cache)
    | none =>
      let l := visit r lo m cache
      let h := visit r hi l.2.1 l.2.2
      let out := select r x l.1 h.1 h.2.1
      (out.1,out.2,h.2.2.insert d out.1)

private def Image (r : Replacement) (d u : BDD) : Prop :=
  Reduced u ∧ ∀ f, eval u f = eval d (r.value f)

private def Valid (r : Replacement) (cs : Cache) :=
  ∀ d u, cs[d]? = some u → Image r d u

private theorem Valid.insert {r : Replacement} {cache : Cache} {d u : BDD}
    (ok : Valid r cache) (h : Image r d u) : Valid r (cache.insert d u) := by
  intro k v hit
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at hit
  split at hit
  · rename_i eq
    subst k
    cases hit
    exact h
  · exact ok _ _ hit

private theorem visit_spec (r : Replacement) (d : BDD) {m : Manager} {cache : Cache}
    (ok : Good m) (valid : Valid r cache) :
    let out := visit r d m cache
    Good out.2.1 ∧ Valid r out.2.2 ∧ Image r d out.1 := by
  induction d generalizing m cache with
  | leaf b => exact ⟨ok,valid,trivial,fun _ => rfl⟩
  | node x lo hi stamp il ih =>
    rw [visit]
    split
    · exact ⟨ok,valid,valid _ _ (by assumption)⟩
    · obtain ⟨ml,vl,rl,tl⟩ := il ok valid
      obtain ⟨mh,vh,rh,th⟩ := ih ml vl
      obtain ⟨good,reduced,truth⟩ := select_spec r x rl rh mh
      refine ⟨good,vh.insert ?_,?_⟩ <;>
        exact ⟨reduced,fun f => by rw [truth,tl,th,eval]⟩

def substitute (r : Replacement) (d : BDD) (m : Manager) : BDD × Manager :=
  let out := visit r d m ∅
  (out.1,out.2.1)

theorem substitute_spec (r : Replacement) (d : BDD) {m : Manager} (h : Good m) :
    Good (substitute r d m).2 ∧ Reduced (substitute r d m).1 ∧
    ∀ f, eval (substitute r d m).1 f = eval d (r.value f) := by
  obtain ⟨ok,_,image⟩ := visit_spec (cache := ∅) r d h (by simp [Valid])
  exact ⟨ok,image⟩

/-- The result is identically false exactly when no assignment of
weak roots can witness a failing idempotent in this bucket. -/
def safe (n : Nat) (d : BDD) :=
  decide ((substitute (roots n) d empty).1 = .leaf false)

theorem safe_iff (n : Nat) (d : BDD) : safe n d = true ↔
    ∀ r : Nat → Bool, eval d (fun x => allowed n r x.1 x.2) ≠ true := by
  obtain ⟨_,red,truth⟩ := substitute_spec (roots n) d empty_good
  rw [safe,decide_eq_true_eq]
  constructor
  · intro eq r
    have h := truth (fun x => r x.1)
    rw [eq] at h
    exact fun ok => Bool.false_ne_true (h.trans ok)
  · intro h
    apply canonical red (show Reduced (.leaf false) from trivial)
    intro f
    rw [truth]
    exact Bool.eq_false_iff.mpr (h fun i => f (i,none))

#print axioms substitute_spec
#print axioms safe_iff
end Risp.HandlerGroup.SizeChange.ROBDD
