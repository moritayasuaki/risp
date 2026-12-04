import EditorWire

open Lean Risp.Editor.Wire

def main (args : List String) : IO UInt32 := do
  let operation ← match args with
    | [] => pure edit
    | ["revise"] => pure revise
    | ["source"] => pure sourceText
    | ["classify"] => pure classification
    | _ => IO.eprintln "usage: editorEdit [revise|source|classify]"; return 1
  let text ← (← IO.getStdin).readToEnd
  match (Json.parse text).bind (operation (text.utf8ByteSize + 1)) with
  | .error message => IO.eprintln message; return 1
  | .ok result => IO.println result.compress; return 0
