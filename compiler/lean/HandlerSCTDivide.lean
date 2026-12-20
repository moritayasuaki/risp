import HandlerSCTPartition
import HandlerSCTSegment
import HandlerSCTLayerBuild

/-!
Balanced divide and conquer for a shortest path in the subset lattice.
The two halves are solved sequentially. The left result supplies the
actual residual roots for the right search. No subset cache or list of
all midpoint choices is retained. A price equal to the exclusive
ceiling denotes failure to improve the incumbent.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

structure Pick where
  order : List Var
  price : Nat
  rest : List BDD

structure Report extends Pick where
  /-- Recursive calls and completed midpoint allocations. -/
  work : Nat
  /-- High water mark of retained root references across search frames. -/
  peak : Nat

def stop (limit width : Nat) : Report := ⟨⟨[],limit,[]⟩,1,width⟩

abbrev Solver := List BDD → List Var → Nat → Report

def trial (solve : Solver) (ds : List BDD) (l r : List Var) (old : Report) : Report :=
  if old.price ≤ l.length + r.length then { old with work := old.work + 1 } else
  let cap := old.price - r.length
  let a := solve ds l cap
  let held := ds.length + old.rest.length
  let cost := old.work + 1 + a.work
  let peak := max old.peak (held + a.peak)
  if cap ≤ a.price then {old with work := cost, peak := peak} else
    let b := solve a.rest r (old.price - a.price)
    let win := if b.price < old.price - a.price then
        Pick.mk (a.order ++ b.order) (a.price + b.price) b.rest
      else old.toPick
    ⟨win,cost + b.work,max peak (held + a.rest.length + b.peak)⟩

def run : Nat → Solver
  | 0 => fun ds _ limit => stop limit ds.length
  | n+1 => fun ds xs limit =>
    if limit ≤ xs.length then stop limit ds.length else
    match xs with
    | [] => ⟨⟨[],0,ds⟩,1,ds.length⟩
    | [v] =>
      let b := problem.step ds v
      if b.1 < limit then ⟨⟨[v],b.1,b.2⟩,1,ds.length + b.2.length⟩
      else stop limit ds.length
    | v :: w :: vs =>
      let all := v :: w :: vs
      halves all (trial (run n) ds) (stop limit ds.length)

structure Result where
  order : List Var
  cost : Nat
  work : Nat
  peak : Nat
  deriving Repr

def solve (ds : List BDD) (xs : List Var) : Result :=
  let limit := count ds
  let a := run (xs.length+1) ds xs limit
  ⟨if a.price < limit then a.order else xs,a.price,a.work,a.peak⟩

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
