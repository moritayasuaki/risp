import HandlerSCTClosed
import HandlerSCTBlocks
import HandlerSCTSharing
import HandlerSCTDisjoint

/-! Polynomial structural certificates shared by connected searches
and the independent components of a larger forest. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive

/-- These certificates require no subset enumeration. -/
def shortcut (ds : List BDD) (xs : List Var) :=
  match Closed.solve ds xs with
  | some a => some a
  | none =>
    match Matching.solve ds xs with
    | some a => some a
    | none =>
      match Sharing.solve ds xs with
      | some a => some a
      | none =>
        match Blocks.solve ds xs with
        | some a => some a
        | none => Disjoint.solve ds xs

theorem shortcut_optimal {ds xs} (h : Live ds xs) (sorted : xs.Pairwise Before)
    {a : Space.Result} (found : shortcut ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  simp only [shortcut] at found
  split at found
  · rename_i b hit
    cases found
    exact Closed.optimal h sorted hit
  split at found
  · rename_i b hit
    cases found
    exact Matching.optimal h sorted hit
  split at found
  · rename_i b hit
    cases found
    exact Sharing.optimal h sorted hit
  split at found
  · rename_i b hit
    cases found
    exact Blocks.optimal h sorted hit
  · exact Disjoint.optimal h sorted found

#print axioms shortcut_optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive
