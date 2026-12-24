import HandlerSCTFallback

/-! Two conjunctions with opposite signs and a distinguished test.
An independent singleton will separate this component from the others. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

def chain (b : Bool) : List Var → BDD
  | [] => .leaf true
  | v :: vs =>
    if b then mk v (.leaf false) (chain b vs)
    else mk v (chain b vs) (.leaf false)

def atom (x : Var) := chain true [x]

def roots (x : Var) (xs : List Var) := [chain true xs, chain false xs, atom x]

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
