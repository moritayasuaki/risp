import IOWrapper
import IOFront
import HostEffects
import IOObservations
import Lean.Data.Json

/-! Execute a Risp source module on the proof's virtual host. The scenario and
report use arrays of byte values for streams and files, so invalid UTF-8 and
partial writes can be compared with native behavior. -/
open Lean Risp Risp.IOCompiler Risp.IOCompiler.Observation Risp.HostEffects

private def field [FromJson α] (s : Json) (name : String) (initial : α) : Except String α := do
  let obj ← s.getObj?
  if let some value := obj.get? name then fromJson? value else return initial

private def parseBytes (j : Json) : Except String Bytes := do
  (← j.getArr?).toList.mapM fun byte => do
    let n ← byte.getNat?
    unless n < 256 do throw "byte outside 0..255"
    return n.toUInt8

private def jsonBytes (bs : Bytes) : Json := toJson (bs.map UInt8.toNat)

private def parseFault (j : Json) : Except String (Nat × Fault) := do
  let idx ← j.getObjValAs? Nat "at"
  let message ← j.getObjValAs? String "message"
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "before" => return (idx,.before message)
  | "writePrefix" => return (idx,.writePrefix (← j.getObjValAs? Nat "count") message)
  | "mkdirPrefix" => return (idx,.mkdirPrefix (← j.getObjValAs? Nat "components") message)
  | "consumeInput" => return (idx,.consumeInput (← j.getObjValAs? Nat "count") message)
  | _ => throw s!"unknown fault: {kind}"

private def fileChanges (j : Json) : Except String (List (String × Option Bytes)) := do
  let edits ← (← field j "files" (Json.mkObj [])).getObj?
  edits.toList.mapM fun (p,v) => do
    if v == Json.null then return (p, none)
    return (p, some (← parseBytes v))

private def pipelineFixture (j : Json) :
    Except String ((List (List String) × PipelineRoute) × PipelineResult) := do
  let commands ← j.getObjValAs? (List (List String)) "commands"
  let route ← match (← j.getObj?).get? "inputBytes" with
    | some v => do pure (PipelineRoute.buffer (← parseBytes v))
    | none => do pure (PipelineRoute.paths (← field j "inputPath" "") (← field j "outputPath" ""))
  let reply : Except String (List UInt32 × Bytes) ← match ← field j "error" (none : Option String) with
    | some msg => pure (.error msg)
    | none => do
      let codes ← j.getObjValAs? (List Nat) "statuses"
      unless codes.all (· < 2^32) do throw "pipeline status exceeds U32"
      pure (.ok (codes.map Nat.toUInt32, ← parseBytes (← field j "outputBytes" (Json.arr #[]))))
  let changes ← fileChanges j
  let stdinConsumed ← field j "stdinConsumed" 0
  let stdout ← parseBytes (← field j "stdout" (Json.arr #[]))
  let stderr ← parseBytes (← field j "stderr" (Json.arr #[]))
  let result : PipelineResult := { reply, changes, stdinConsumed, stdout, stderr }
  return ((commands,route),result)

private def processFixture (j : Json) : Except String ((String × List String) × ProcessResult) := do
  let program ← j.getObjValAs? String "program"
  let args ← j.getObjValAs? (List String) "args"
  let changes ← fileChanges j
  let error ← field j "error" (none : Option String)
  if let some msg := error then return ((program,args), ⟨.error msg, changes⟩)
  let status ← j.getObjValAs? Nat "status"
  unless status < 2^32 do throw "process status exceeds U32"
  let stdout ← field j "stdout" ""
  let stderr ← field j "stderr" ""
  return ((program,args), ⟨.ok (status.toUInt32, stdout, stderr), changes⟩)

private def int64Field (obj : Json) (name : String) : Except String Int64 := do
  let value ← obj.getObjValAs? Int name
  let n := Int64.ofInt value
  unless n.toInt == value do throw s!"{name} exceeds I64"
  return n

private def simulate (sourceBytes : ByteArray) (scenario : Json) : Except String Json := do
  let m ← IOFront.prepare sourceBytes
  let entry ← scenario.getObjValAs? String "entry"
  let args ← m.inputs entry (← field scenario "args" ([] : List String))
  let _ ← m.checkEntry entry args
  let input ← parseBytes (← field scenario "stdin" (Json.arr #[]))
  let stdinChunks ← field scenario "stdinChunks" ([] : List Nat)
  unless stdinChunks.all (0 < ·) do throw "stdin delivery limits must be positive"
  let rawFiles ← (← field scenario "files" (Json.mkObj [])).getObj?
  let files ← rawFiles.toList.mapM fun (p, j) => do return (canonical p, ← parseBytes j)
  let enabled ← field scenario "signalsEnabled" false
  let arrivals ← field scenario "signals" ([] : List Nat)
  let faults ← (← field scenario "faults" ([] : List Json)).mapM parseFault
  unless (faults.map Prod.fst).Nodup do throw "duplicate fault index"
  let depth ← field scenario "depth" 512
  let rawDirs ← (← field scenario "directories" (Json.mkObj [])).getObj?
  let dirs ← rawDirs.toList.mapM fun (p,v) => do return (canonical p, ← fromJson? (α := List String) v)
  let dirPaths := ("." :: dirs.flatMap (fun (p,_) => p :: prefixes p) ++
    files.flatMap (fun (p,_) => (prefixes p).dropLast) ++
    (if (files.map Prod.fst ++ dirs.map Prod.fst).any (·.startsWith "/") then ["/"] else [])).eraseDups
  if files.any (fun (p,_) => dirPaths.contains p) then throw "fixture path is both a file and a directory"
  let rawEnv ← (← field scenario "environment" (Json.mkObj [])).getObj?
  let env ← rawEnv.toList.mapM fun (name,v) => do return (name, ← v.getStr?)
  let processes ← (← field scenario "processes" ([] : List Json)).mapM processFixture
  let pipelines ← (← field scenario "pipelines" ([] : List Json)).mapM pipelineFixture
  let millis ← field scenario "wallMillis" (0 : Int)
  let tempPaths ← field scenario "tempPaths" ([] : List String)
  let metadata ← (← field scenario "metadata" (Json.mkObj [])).getObj?
  let infos ← metadata.toList.mapM fun (p,v) => do
    let kind ← v.getObjValAs? String "kind"
    unless ["file","directory","symlink","other","missing"].contains kind do throw "unknown file kind"
    return (canonical p, kind, ← int64Field v "size", ← int64Field v "modified")
  let aliases ← (← field scenario "resolvedPaths" (Json.mkObj [])).getObj?
  let resolved ← aliases.toList.mapM fun (p,v) => do return (canonical p, ← v.getStr?)
  let configured ← (← field scenario "configuredProcesses" ([] : List Json)).mapM fun j => do
    let ((program,args),reply) ← processFixture j
    let cwd ← j.getObjValAs? String "cwd"
    let env ← (← field j "env" (Json.mkObj [])).getObj?
    let pairs ← env.toList.mapM fun (k,v) => do return (k, ← v.getStr?)
    let timeout ← j.getObjValAs? Nat "timeoutMs"
    unless timeout < 2^32 do throw "timeout exceeds U32"
    return ((program,args,cwd,pairs,timeout.toUInt32),reply)
  let world : World := {
    wallMillis := millis
    tempPaths
    fileInfoReply := fun p => infos.lookup p
    resolvePath := fun p => .ok ((resolved.lookup p).getD p)
    configuredProcess := fun p argv cwd env ms _ => (configured.lookup (p,argv,cwd,env,ms)).getD ⟨.error "executable not found",[]⟩
    stdinChunks
    stdin := input
    files := fun p => files.lookup p
    signalsEnabled := enabled
    filePaths := files.map Prod.fst
    dirPaths
    directoryEntries := fun p => (dirs.lookup p).orElse fun _ => if dirPaths.contains p then some [] else none
    environment := fun n => env.lookup n
    pipeline := fun commands route _ _ => (pipelines.lookup (commands,route)).getD {reply := .error "pipeline unavailable"}
    process := fun p args _ => (processes.lookup (p,args)).getD ⟨.error "executable not found", []⟩ }
  -- Only materialize the tick reached by this request. Sparse late signal or
  -- fault injections do not require allocating all preceding empty ticks.
  let host : IOEffects.Handler World := fun q w =>
    let i := w.requests.length
    handle q {w with schedule := [⟨arrivals.contains i, faults.lookup i⟩]}
  let tree := IOCEK.invoke (m.decls.lookup ·) depth entry args
  let report := observe host tree world
  let (status, value, error) ← match report.result with
    | none => pure ("cutoff",Json.null,Json.null)
    | some (.ok v) => do
      let some text := IOWrapper.portable v | throw "nonportable return value"
      pure ("ok",Json.str text,Json.null)
    | some (.error e) => pure ("error",Json.null,Json.str e)
  let cli := IOWrapper.interpreterFinish (IOWrapper.suppress m entry) report
  let w := report.state
  let paths := w.filePaths.eraseDups
  let image := paths.filterMap fun p => (w.files p).map fun data => (p,jsonBytes data)
  let dirImage := w.dirPaths.eraseDups.filterMap fun p => (directory w.toDevices p).toOption.map fun children => (p,toJson children)
  return Json.mkObj [("status",status),("value",value),("error",error),
    ("exit",toJson cli.exit),("cliStdout",jsonBytes cli.world.stdout),("cliStderr",jsonBytes cli.world.stderr),
    ("stdout",jsonBytes w.stdout),("stderr",jsonBytes w.stderr),("stdin",jsonBytes w.stdin),
    ("files",Json.mkObj image),("directories",Json.mkObj dirImage),("pending",toJson w.pending),
    ("requests",toJson (w.requests.map (·.effect.name)))]

def main (args : List String) : IO UInt32 := do
  let [path, scenario] := args | IO.eprintln "usage: ioObserve MODULE SCENARIO.json"; return 2
  let bytes ← IO.FS.readBinFile path
  let json ← IO.FS.readFile scenario
  match (Json.parse json).bind (simulate bytes) with
  | .error msg => IO.eprintln msg; return 1
  | .ok report => IO.println report.compress; return 0
