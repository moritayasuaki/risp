import HandlerSCTLayout

/-!
Keep tests for weak fixed points in the current order. Slot variables
already use physical levels, but arc origins and the graph width refer
to logical arguments. An arbitrary permutation may move a valid origin
outside the physical prefix of length n, or the converse.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

/-- Root tests inspect the bound only to check the single arc origin.
Translate that check to the physical origin using the logical width. -/
private def orderedTest (p : Layout) (n : Nat) (x : Var) (b : Bool) : BDD :=
  match x.2 with
  | none => rootTest n x b
  | some (k,s) =>
    let j := p.encode k
    rootTest (if k < n then j+1 else 0) (x.1,some (j,s)) b

private theorem orderedTest_eval (p : Layout) (n : Nat) (x : Var) (b : Bool)
    (f : Var → Bool) :
    eval (orderedTest p n x b) f =
      (allowed n (fun i => f (p.encode i,none)) (p.decode x.1) x.2 == b) := by
  rcases x with ⟨i,_ | ⟨k,s⟩⟩
  · simp [orderedTest,rootTest_eval,allowed]
  have eq : p.encode k = i ↔ k = p.decode i :=
    ⟨fun e => by rw [← e,Layout.decode_encode], fun e => by rw [e,Layout.encode_decode]⟩
  by_cases within : k < n <;>
    simp [orderedTest,rootTest_eval,allowed,eq,within]

def rootsAt (p : Layout) (n : Nat) : Replacement where
  test := orderedTest p n
  value f := p.pull (fun x => allowed n (fun i => f (p.encode i,none)) x.1 x.2)
  reduced x b := by
    rcases x with ⟨i,_ | ⟨k,s⟩⟩ <;> simp only [orderedTest] <;> apply rootTest_reduced
  truth := orderedTest_eval p n

def safeAt (p : Layout) (n : Nat) (d : BDD) : Bool :=
  decide ((substitute (rootsAt p n) d empty).1 = .leaf false)

theorem safeAt_iff (p : Layout) (n : Nat) (d : BDD) : safeAt p n d = true ↔
    ∀ r : Nat → Bool, eval d (p.pull (fun x => allowed n r x.1 x.2)) ≠ true := by
  obtain ⟨_,red,truth⟩ := substitute_spec (rootsAt p n) d empty_good
  rw [safeAt,decide_eq_true_eq]
  constructor
  · intro eq r
    have h := truth (fun x => r (p.decode x.1))
    rw [eq,eval] at h
    simp only [rootsAt,Layout.decode_encode] at h
    exact fun ok => Bool.false_ne_true (h.trans ok)
  · intro h
    apply canonical red (show Reduced (.leaf false) from trivial)
    intro f
    rw [truth]
    exact Bool.eq_false_iff.mpr (h fun i => f (p.encode i,none))

theorem safeAt_natural (n : Nat) (d : BDD) :
    safeAt Layout.natural n d = safe n d := by
  rw [Bool.eq_iff_iff,safeAt_iff,safe_iff]
  rfl

#print axioms safeAt_iff
#print axioms safeAt_natural
end Risp.HandlerGroup.SizeChange.ROBDD
