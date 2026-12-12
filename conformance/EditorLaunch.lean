import Lean
import EditorSafety

/-! Exercise the exact actions covered by the Lean launch lemmas through the
ordinary interpreter. For each action all eight Boolean inputs are compared,
including states that the UI normally filters out. -/
open Risp.EditorLaunch

-- Keep the focused editor check independent of the release test harness.
open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`EditorLaunch, `EditorSafety, `EditorConsole, `EditorConsoleSource, `EditorBudget, `EditorFilter]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut audited : NameMap Nat := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    match info with
    | .thmInfo .. | .axiomInfo .. =>
      let extra := (← collectAxioms name).filter fun ax => !allowed.contains ax
      unless extra.isEmpty do throwError "{name} depends on {extra}"
      audited := audited.insert owner (audited.getD owner 0 + 1)
    | _ => pure ()
  for m in modules do
    unless audited.contains m do throwError "No proof declarations audited in {m}"
  logInfo m!"Audited {audited.toList.foldl (fun n item => n + item.2) 0} editor declarations."

private def textArg (value : String) : String :=
  "(string " ++ Risp.Strings.encode value ++ ")"

private def flagArg (b : Bool) : String :=
  if b then "(boolean #t)" else "(boolean #f)"

def main : IO Unit := do
  let events := ["run", "run-full", "failed", "started", "stopped", "stop", "exited",
                 "check", "changed"]
  let flags := [false, true]
  for event in events do
    for dirty in flags do
      for running in flags do
        for inputOpen in flags do
          let args := #["run", "interpreter/editor/editor.risp", "editor-action",
                        textArg event, flagArg dirty, flagArg running, flagArg inputOpen]
          let some commands := requests event dirty running inputOpen
            | throw <| IO.userError s!"No Lean interpretation for {args}"
          let expected := "(list" ++ String.join (commands.map fun x => " " ++ textArg x) ++ ")\n"
          let result ← IO.Process.output { cmd := "target/debug/risp", args }
          unless result.exitCode == 0 && result.stdout == expected && result.stderr.isEmpty do
            throw <| IO.userError s!"Controller mismatch for {args}\nExpected {expected}Received {result.stdout} {result.stderr}"
  IO.println s!"Lean and risp agree on {events.length * 8} launch, completion and inspection cases."
