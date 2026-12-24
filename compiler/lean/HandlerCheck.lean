import HandlerInputCheck
import Lean.Data.Json

open Risp
open HandlerValidation (check lookup)

private def usage := "usage: handlerCheck module|script PROGRAM.risp OUTPUT.rs\n" ++
  "       handlerCheck effects PROGRAM.risp ENTRY [--stage N]\n" ++
  "       handlerCheck optimal PROGRAM.risp MODULE.rs ENTRY\n" ++
  "       handlerCheck terminates PROGRAM.risp MODULE.rs ENTRY [--arg VALUE]... [--depth N]\n" ++
  "       handlerCheck trace PROGRAM.risp MODULE.rs ENTRY [--arg VALUE]... [--depth N] [--input TEXT] [--signal] [--partial-write INDEX BYTES] [--state] [--result]"

private structure Scenario where
  args : List String := []
  depth : Option Nat := none
  result : Bool := false
  signal : Bool := false
  input : Option String := none
  fault : Option (Nat × Nat) := none
  state : Bool := false

private def options (s : Scenario) : List String → Except String Scenario
  | [] => pure s
  | "--state" :: rest => options { s with state := true } rest
  | "--result" :: rest => options {s with result := true} rest
  | "--signal" :: rest => options {s with signal := true} rest
  | "--arg" :: a :: rest => options {s with args := a :: s.args} rest
  | "--depth" :: a :: rest => do
    if s.depth.isSome then throw "duplicate --depth"
    let some d := a.toNat? | throw "expected a nonnegative depth"
    options {s with depth := some d} rest
  | "--input" :: a :: rest => do
    if s.input.isSome then throw "duplicate --input"
    options { s with input := some a } rest
  | "--partial-write" :: i :: n :: rest => do
    if s.fault.isSome then throw "duplicate --partial-write"
    let some index := i.toNat? | throw "expected a zero-based host request index"
    let some count := n.toNat? | throw "expected a byte count"
    options { s with fault := some (index, count) } rest
  | _ => throw usage

private def quoteText (s : String) := (Lean.Json.str s).compress

private def eventLine : ContLinear.Event → String
  | .create id _ => s!"Create({id})"
  | .resume id _ _ => s!"Resume({id})"
  | .host (.print s) .. => "print " ++ quoteText s
  | .host (.eprint s) .. => "eprint " ++ quoteText s
  | .host (.readFile p) .. => "read-file " ++ quoteText p
  | .host (.writeFile p s) .. => "write-file " ++ quoteText p ++ " " ++ quoteText s
  | .host q .. => q.effect.name

private def byteList (xs : List UInt8) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def finalState (r : ContLinear.Report HostEffects.World) : List String :=
  let w := r.state
  let paths : List String := r.events.filterMap fun
    | .host (.writeFile p _) .. => some (HostEffects.canonical p)
    | _ => none
  ["stdin " ++ byteList w.stdin, "stdout " ++ byteList w.stdout, "stderr " ++ byteList w.stderr] ++
    paths.eraseDups.map fun p =>
      "file " ++ quoteText p ++ " " ++ ((w.files p).map byteList).getD "absent"

private def argument (callbacks : List (String × IOFront.Ty)) : IOFront.Ty → String → Except String IOCompiler.Val
  | .str, s => pure (.str s)
  | .word, s => do
    let some n := s.toNat? | throw "expected a U32 argument"
    unless n < UInt32.size do throw "argument outside U32 range"
    return .word n.toUInt32
  | .boolean, "true" | .boolean, "#t" => pure (.boolean true)
  | .boolean, "false" | .boolean, "#f" => pure (.boolean false)
  | .unit, "unit" => pure .unit
  | ty@(.fnTy ..), name =>
    if callbacks.contains (name,ty) then pure (.fnVal name)
    else throw "unknown callback or wrong signature"
  | _, _ => throw "argument does not match parameter type"

private def renderResult : IOCompiler.Val → String
  | .str s => quoteText s
  | .word n => toString n
  | .boolean b => toString b
  | .unit => "unit"
  | _ => "<function>"

private def arguments (s : Scenario) {row} (f : HandlerExtension.Family row) :
    Except String (List IOCompiler.Val) := do
  unless s.args.length == f.params.length do
    throw (if f.params.length == 1 then "expected 1 argument" else s!"expected {f.params.length} arguments")
  (f.params.zip s.args.reverse).mapM fun (t, v) => argument f.callbacks t v

private def preview (e : HandlerExtension.Entry) (s : Scenario) :
    Except String (DeepHandlers.Code false) := do
  if let some f := e.family then
    let args ← arguments s f
    match s.depth with
    | some d => return f.program args d
    | none =>
      let some strategy := HandlerGroup.automatic f args
        | throw "no well-founded derivation for the whole entry. Use --depth N to trace a finite prefix"
      return strategy.code
  if s.depth.isSome then throw "--depth applies to general recursive groups"
  if s.args.length > 1 then throw "duplicate --arg"
  unless !s.args.isEmpty == e.takesArgument do
    throw (if e.takesArgument then "expected --arg VALUE" else "entry takes no arguments")
  return e.program (s.args.headD "") ""

/-- Inspect the execution assigned to this exact checked module. The virtual
host never reads or writes the filesystem of the machine running the checker. -/
private def prediction (src rust : ByteArray) (name : String) (args : List String) :
    Except String String := do
  let m ← check .module src rust
  let entry ← lookup m name 0
  let s ← options {} args
  let program ← preview entry s
  let w : HostEffects.World := {
    stdin := HostEffects.bytes (s.input.getD "")
    signalsEnabled := true
    pending := s.signal }
  let target := DeepHandlers.execute 0 program
  let world ← match s.fault with
    | none => pure w
    | some (index,count) => do
      -- Check the site before allocating a schedule. The failure does not
      -- affect the prefix up to this request.
      let prior := DeepHandlers.report HostEffects.handle target w
      let requests : List IOEffects.Request := prior.events.filterMap fun
        | .host q .. => some q
        | _ => none
      match requests[index]? with
      | some (.writeFile ..) | some (.print _) | some (.eprint _) =>
        pure {w with schedule := List.replicate index {} ++ [{fault := some (.writePrefix count "partial write")}]}
      | _ => throw "partial write requires an existing output request"
  let r := DeepHandlers.report HostEffects.handle target world
  let status := match r.result with
    | some (.ok v) => if s.result then ["result " ++ renderResult v, "ok"] else ["ok"]
    | some (.error _) => ["failed"]
    | none => ["cutoff"]
  let summary := if s.state then finalState r else []
  return String.intercalate "\n" (r.events.map eventLine ++ summary ++ status)

/-- Prove termination against all modeled hosts. No scenario-specific reply
may be used to obtain this certificate. -/
private def termination (src rust : ByteArray) (name : String) (args : List String) :
    Except String String := do
  let s ← options {} args
  if s.input.isSome || s.signal || s.fault.isSome || s.state || s.result then
    throw "terminates accepts only --arg and --depth"
  let _ ← HandlerGroup.certify src rust name s.depth (arguments s)
  return "verified"

/-- Print zero-based logical slots. Dense internal test numbers and the
dynamic block layout are private to the validator. -/
private def ordering (src rust : ByteArray) (name : String) : Except String String := do
  let checked ← HandlerGroup.optimalOrder src rust name
  let r := checked.evidence.val
  let tests := r.order.map fun (i,a) => match a with
    | none => s!"{i}:none"
    | some (j,true) => s!"{i}:strict({j})"
    | some (j,false) => s!"{i}:weak({j})"
  let status := if r.sparse then "complete"
    else if r.subsets == 0 then "skipped"
    else if r.recovered then "recovered" else "overflow"
  let cut := if r.cutVisits == 0 then "" else s!" cut-visits {r.cutVisits}"
  let extra := if r.replay == 0 then "" else s!" replay {r.replay} expanded {r.expanded}"
  let rolling := if r.rolling == 0 then "" else s!"\nrolling subsets {r.rolling} peak-layer-key-refs {r.layerPeak}"
  let signed := if r.assignments then s!"\nassignment leaf budget {r.assignmentBudget}" else ""
  let missing := if r.extras == 0 then "" else s!"\nmissing-decision visits {r.extras}"
  let method := if r.coverVisits > 0 then s!"\ncover subsets {r.coverVisits}"
    else if r.projectWork > 0 then s!"\nprojection work {r.projectWork} peak-roots {r.projectPeak}"
    else if r.recovered && r.subsets == 0 then "\nstructural certificate verified" else ""
  return String.intercalate "\n" [
    s!"variables {tests.length}",
    s!"nodes {r.before} -> {r.after}",
    s!"roots {r.rootCount} largest-component {r.largest}",
    s!"sparse {status} subsets {r.subsets} repairs {r.repairs}{cut}{extra}{method}{rolling}{signed}{missing}",
    s!"balanced work {r.work} peak-roots {r.peak}",
    "order [" ++ ", ".intercalate tests ++ "]",
    "verified"]

private def printResult : Except String String → IO UInt32
  | .ok text => do IO.println text; return 0
  | .error e => do IO.eprintln e; return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [mode, src, art] =>
    if mode == "effects" then return ← mainEffects src art 0
    let kind ← match mode with
      | "module" => pure HandlerArtifact.Artifact.module
      | "script" => pure HandlerArtifact.Artifact.script
      | _ => IO.eprintln usage; return 2
    let result := check kind (← IO.FS.readBinFile src) (← IO.FS.readBinFile art)
    printResult (result.map fun _ => "verified")
  | ["effects", src, name, "--stage", n] =>
    let some stage := n.toNat? | IO.eprintln "expected a stage number"; return 2
    mainEffects src name stage
  | ["optimal", src, art, name] =>
    printResult (ordering (← IO.FS.readBinFile src) (← IO.FS.readBinFile art) name)
  | "terminates" :: src :: art :: name :: opts =>
    printResult (termination (← IO.FS.readBinFile src) (← IO.FS.readBinFile art) name opts)
  | "trace" :: src :: art :: name :: opts =>
    printResult (prediction (← IO.FS.readBinFile src) (← IO.FS.readBinFile art) name opts)
  | _ => IO.eprintln usage; return 2
where
  mainEffects (src name : String) (stage : Nat) : IO UInt32 := do
    let row := HandlerValidation.effects (← IO.FS.readBinFile src) name stage
    printResult (row.map fun ops => "(" ++ " ".intercalate (ops.map IOEffects.Effect.name) ++ ")")
