import Lean.Data.Json
import Loans

open Lean Risp.Flow

namespace Risp.GraphCheck

private abbrev Parse := Except String

private def bounded (n : Nat) (j : Json) : Parse (Fin n) := do
  let i ← j.getNat?
  if h : i < n then return ⟨i,h⟩ else throw s!"index {i} outside table of length {n}"

private def place (j : Json) : Parse Place := do
  let #[root,path] ← j.getArr? | throw "expected [root,path]"
  let fields ← (← path.getArr?).toList.mapM fun index => do
    match ← index.getNat? with
    | 0 => return false
    | 1 => return true
    | _ => throw "invalid field index"
  return ⟨← root.getNat?,fields⟩

private def memory (leaves : Array Place) (j : Json) : Parse (MemOp (Fin leaves.size) Unit) := do
  let op ← j.getArr?
  let checkedPlace := fun raw => do
    let p ← place raw
    unless leaves.any (fun l => Risp.Loans.within l p) do throw "place does not select any leaf"
    return p
  match op with
  | #[.str "idle"] => return .idle
  | #[.str "read",p] => return .read (← checkedPlace p)
  | #[.str "move",p] => return .move (← checkedPlace p)
  | #[.str "replace",p] => return .replace (← checkedPlace p) (fun _ => ())
  | #[.str "assign",r] =>
    let r ← r.getNat?
    unless leaves.any (fun l => l.root == r) do throw "unknown owner"
    return .assignRoot r (fun _ => ())
  | _ => throw "malformed ownership event"

private def loan (h : Nat) (j : Json) : Parse (Risp.Loans.Event (Fin h)) := do
  match ← j.getArr? with
  | #[.str "pass"] => return .pass
  | #[.str "owner",p,exclusive] => return .owner (← place p) (← exclusive.getBool?)
  | #[.str "issue",g,p] => return .issue (← bounded h g) (← place p)
  | #[.str "use",g,write] => return .use (← bounded h g) (← write.getBool?)
  | #[.str "dispatch",gs] => return .dispatch (← (← gs.getArr?).toList.mapM (bounded h))
  | _ => throw "malformed loan event"

def verifyFunction (json : Json) : Parse Unit := do
  let leaves ← (← (← json.getObjVal? "leaves").getArr?).mapM place
  if !(leaves.toList.eraseDups == leaves.toList) then throw "duplicate leaf"
  let footprints ← (← (← json.getObjVal? "loans").getArr?).mapM fun raw => do
    let #[p,mode] ← raw.getArr? | throw "malformed footprint"
    return Risp.Loans.Footprint.mk (← place p) (← mode.getBool?)
  let nodes ← (← json.getObjVal? "nodes").getArr?
  let entry ← bounded nodes.size (← json.getObjVal? "entry")
  let ops ← nodes.mapM fun j => do
    let succ ← (← (← j.getObjVal? "succ").getArr?).toList.mapM (bounded nodes.size)
    let m ← memory leaves (← j.getObjVal? "memory")
    let e ← loan footprints.size (← j.getObjVal? "loan")
    return (succ, m, e)
  if h : ops.size = nodes.size then
    let facts := ops.toVector.cast h
    let cfg : Risp.Flow.Resolved nodes.size leaves.size Unit :=
      ⟨fun i => (facts[i]).2.1,fun i => (facts[i]).1,fun l => leaves[l],entry,fun _ => false⟩
    let obligations : Risp.Loans.Program nodes.size footprints.size :=
      ⟨fun g => footprints[g],fun i => (facts[i]).2.2,cfg.succ,entry⟩
    unless cfg.check.isSome do throw "initialization failed"
    unless obligations.check.isSome do throw "loan checking failed"
  else throw "invalid graph shape"

end Risp.GraphCheck

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: graphCheck FILE"; return 2
  let input ← IO.FS.readFile file
  let result := do
    let functions ← (← Json.parse input).getArr?
    for f in functions do Risp.GraphCheck.verifyFunction f
    return functions.size
  match result with
  | .error msg => IO.eprintln s!"GraphError: {msg}"; return 1
  | .ok count => IO.println s!"Verified {count} resolved graphs"; return 0
