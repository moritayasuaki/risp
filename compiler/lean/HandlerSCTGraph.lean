import Std

/-!
An edge points from a caller to a callee. Each output slot has at
most one known source in the current primitive language. The second
field records strict decrease. A missing arc means no information.
-/
namespace Risp.HandlerGroup.SizeChange

abbrev Arc := Option (Nat × Bool)

structure Graph where
  src : String
  dst : String
  arcs : List Arc
  deriving DecidableEq, Repr

def follow (xs : List Arc) : Arc → Arc
  | none => none
  | some (i,strict) =>
    match xs[i]? with
    | some (some (j,prior)) => some (j,prior || strict)
    | _ => none

def compose (a b : Graph) : Graph :=
  ⟨a.src, b.dst, b.arcs.map (follow a.arcs)⟩

/-- Index either the successor names (cycle pruning) or the graphs
themselves (path extension) in one traversal of the original edges. -/
def bySource (f : Graph → α) (gs : List Graph) : Std.TreeMap String (List α) :=
  gs.foldr (fun g m => m.insert g.src (f g :: m.getD g.src [])) {}

theorem bySource_eq (f : Graph → α) (gs : List Graph) (s : String) :
    (bySource f gs).getD s [] = (gs.filter (fun g => g.src == s)).map f := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change ((bySource f gs).insert g.src (f g :: (bySource f gs).getD g.src [])).getD s [] = _
    simp only [Std.TreeMap.getD_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
    by_cases eq : g.src = s <;> simp [eq,ih]

end Risp.HandlerGroup.SizeChange
