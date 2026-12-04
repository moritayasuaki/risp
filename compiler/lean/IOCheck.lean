import IORefinement

open Risp

private def stageQuery (path name : String) (stageText : String) (claim : Option String) :
    IO (Except String String) := do
  let src ← IO.FS.readBinFile path
  return do
    let some stage := stageText.toNat? | throw "expected a nonnegative callback stage"
    let m ← IOFront.prepare src
    let some entry := m.find? (fun f => f.isPublic && f.name == name) | throw "unknown entry"
    unless stage ≤ entry.result.callbackDepth do throw "callback stage exceeds the entry's return type"
    let inferred := IOFactoryRows.infer m.callbackDepth m.decls name stage
    match claim with
    | none => return IORefinement.formatStageScheme inferred
    | some text =>
      let row ← IORefinement.readStageScheme entry.params.length m.callbackDepth text
      unless IORefinement.stageCovers inferred row do throw "effect row omits an operation or callback row"
      return "verified"

private def verify (args : List String) : IO (Except String String) := do
  match args with
  | ["effects",path,name] => stageQuery path name "0" none
  | ["effects",path,name,"--stage",k] => stageQuery path name k none
  | ["row",path,name,text] => stageQuery path name "0" (some text)
  | ["row",path,name,"--stage",k,text] => stageQuery path name k (some text)
  | mode :: path :: artifact :: rest =>
    let src ← IO.FS.readBinFile path
    let bytes ← IO.FS.readBinFile artifact
    return do
      let some rust := String.fromUTF8? bytes | throw "artifact contains invalid UTF-8"
      let kind ← match mode,rest with
        | "module",[] => pure IOArtifact.Artifact.module
        | "script",[] => pure IOArtifact.Artifact.script
        | "call",entry :: vs => do
          let m ← IOFront.prepare src
          pure (.call entry (← m.inputs entry vs))
        | _,_ => throw "expected module SOURCE RUST, script SOURCE RUST, or call SOURCE RUST ENTRY [VALUE]..."
      let _ ← IOArtifact.check src rust kind
      return "verified"
  | _ => return .error "usage: ioCheck effects SOURCE ENTRY [--stage N] | row SOURCE ENTRY [--stage N] ROW | module SOURCE RUST | script SOURCE RUST | call SOURCE RUST ENTRY [VALUE]..."

def main (args : List String) : IO UInt32 := do
  match ← verify args with
  | .ok message => IO.println message; return 0
  | .error reason => IO.eprintln reason; return 1
