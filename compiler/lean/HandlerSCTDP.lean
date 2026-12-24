import HandlerSCTBaseline

/-!
Top-down subset dynamic programming for a shared ROBDD forest.
Deleting a test preserves the relative order of the remaining support,
so a sublist is a canonical key within this single search. Cache only
complete optimal suffixes. A prefix cost never enters the memo table.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP

structure Choice where
  order : List Var
  cost : Nat
  deriving Repr

structure Work where
  memo : Std.HashMap (List Var) Choice := ∅
  expanded : Nat := 0
  hits : Nat := 0
  pruned : Nat := 0

def save (w : Work) (xs : List Var) (c : Choice) : Work :=
  { w with memo := w.memo.insert xs c, expanded := w.expanded + 1 }

/-- Recheck the lower bound after each improvement. Ties retain the
current solution, starting with the original order of this subproblem. -/
def loop (visit : Var → Choice → Work → Choice × Work) (lower : Nat) :
    List Var → Choice → Work → Choice × Work
  | [], best, w => (best,w)
  | v :: vs, best, w =>
    if best.cost ≤ lower then
      (best,{w with pruned := w.pruned + vs.length + 1})
    else
      let out := visit v best w
      loop visit lower vs (if out.1.cost < best.cost then out.1 else best) out.2

def run : Nat → List BDD → List Var → Work → Choice × Work
  | 0, _, xs, w =>
    match w.memo[xs]? with
    | some c => (c,{w with hits := w.hits + 1})
    | none => (⟨[],0⟩,save w xs ⟨[],0⟩)
  | n+1, ds, xs, w =>
    match w.memo[xs]? with
    | some c => (c,{w with hits := w.hits + 1})
    | none =>
      let visit := fun v (best : Choice) (cache : Work) =>
        let b := problem.step ds v
        let ys := xs.erase v
        -- This lower bound discards one candidate only. It is never
        -- stored as an optimum for another path to the same child.
        if best.cost ≤ b.1 + problem.bound b.2 ys then
          (best,{cache with pruned := cache.pruned + 1})
        else
          let child := run n b.2 ys cache
          (Choice.mk (v :: child.1.order) (b.1 + child.1.cost),child.2)
      let out := loop visit (problem.bound ds xs) xs ⟨xs,count ds⟩ w
      (out.1,save out.2 xs out.1)

/-- Only the optimum and the final sweep's counters escape the cache. -/
structure Result extends Choice where
  expanded : Nat
  hits : Nat
  pruned : Nat
  deriving Repr

def solve (ds : List BDD) (xs : List Var) : Result :=
  let (c,w) := run xs.length ds xs {}
  ⟨c,w.expanded,w.hits,w.pruned⟩

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP
