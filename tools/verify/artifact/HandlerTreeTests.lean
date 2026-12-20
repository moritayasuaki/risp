import HandlerGroupTotal

/- A complete binary signal tree of height 16 has 131,071 nodes.
Only the all-true path reaches the final leaf. -/
open Risp Risp.HandlerGroup

private def signals : Nat → Bool → DeepHandlers.Flow 0 0
  | 0, false => .done {value := .unit}
  | 0, true => .cutoff
  | d+1, last => .ask .signalPending (fun b => signals d (last && b)) none

#guard finishes (signals 16 false)
#guard !finishes (signals 16 true)
#guard Strings.check Strings.feasible (signals 16 false)
#guard !Strings.check Strings.feasible (signals 16 true)

private def marked (level : Nat) : DeepHandlers.Flow 0 0 :=
  .ask (.sleepMs 0) (fun _ => .done {value := .unit}) (some level)

#guard Strings.height Strings.feasible
  (.ask .signalPending (fun (b : Bool) => marked (if b then 3 else 500)) none) == some 500
#guard Strings.height Strings.feasible
  (.ask .signalPending (fun (b : Bool) => marked (if b then 500 else 3)) none) == some 500
