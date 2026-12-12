import ContArtifact

/-- Validate the complete output of `risp emit FILE` against its original source. -/
def main (args : List String) : IO UInt32 := do
  let [mode, src, art] := args | IO.eprintln "usage: contCheck module|script PROGRAM.risp OUTPUT.rs"; return 2
  let kind ← match mode with
    | "module" => pure Risp.ContArtifact.Artifact.module
    | "script" => pure Risp.ContArtifact.Artifact.script
    | _ => IO.eprintln "expected module or script"; return 2
  let some text := String.fromUTF8? (← IO.FS.readBinFile art)
    | IO.eprintln "Rust output contains invalid UTF-8"; return 1
  let checked := Risp.ContArtifact.check kind (← IO.FS.readBinFile src) text
  match checked with
  | .ok _ => IO.println "verified"; return 0
  | .error e => IO.eprintln e; return 1
