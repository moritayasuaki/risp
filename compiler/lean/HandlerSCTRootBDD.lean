import HandlerSCTRoots
import HandlerSCTBDD

/-!
Substitute the weak-root test for a graph variable. A nonlocal arc
uses two root bits. Test the earlier slot first, regardless of the
direction of the arc. Both polarities share this variable ordering.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

private def bit (i : Nat) (b : Bool) : BDD :=
  mk (i,none) (.leaf (!b)) (.leaf b)

private theorem bit_reduced (i b) : Reduced (bit i b) :=
  mk_reduced trivial trivial trivial trivial

private theorem bit_after {i k : Nat} (lt : i < k) (b : Bool) : After (i,none) (bit k b) := by
  unfold bit mk
  split
  · trivial
  · exact Or.inl lt

/-- Test whether the given slot and arc are compatible with the
root assignment (or incompatible when b is false). -/
def rootTest (n : Nat) (x : Var) (b : Bool) : BDD :=
  let i := x.1
  match x.2 with
  | none => bit i (!b)
  | some (k,s) =>
    if i = k then
      if s then .leaf (!b) else bit i b
    else if k < n then
      if i < k then mk (i,none) (bit k b) (.leaf (!b))
      else mk (k,none) (.leaf (!b)) (bit i (!b))
    else .leaf (!b)

theorem rootTest_reduced (n x b) : Reduced (rootTest n x b) := by
  rcases x with ⟨i,_ | ⟨k,s⟩⟩
  · exact bit_reduced _ _
  simp only [rootTest]
  split
  · split
    · trivial
    · exact bit_reduced _ _
  split
  · split
    · exact mk_reduced (bit_reduced _ _) trivial (bit_after (by assumption) _) trivial
    · exact mk_reduced trivial (bit_reduced _ _) trivial (bit_after (by omega) _)
  · trivial

theorem rootTest_eval (n x b f) :
    eval (rootTest n x b) f = (allowed n (fun i => f (i,none)) x.1 x.2 == b) := by
  rcases x with ⟨i,_ | ⟨k,s⟩⟩
  · cases h : f (i,none) <;> cases b <;> simp [rootTest,bit,eval_mk,eval,allowed,h]
  by_cases same : i = k
  · subst k
    cases h : f (i,none) <;> cases s <;> cases b <;>
      simp [rootTest,bit,eval_mk,eval,allowed,h]
  simp only [rootTest,if_neg same]
  by_cases bound : k < n
  · cases hi : f (i,none) <;> cases hk : f (k,none) <;>
      by_cases order : i < k <;> simp [order,bit,eval_mk,eval,allowed,hi,hk,bound,Ne.symm same]
  · cases h : f (i,none) <;> simp [bound,eval,allowed,h,Ne.symm same]

#print axioms rootTest_reduced
#print axioms rootTest_eval

end Risp.HandlerGroup.SizeChange.ROBDD
