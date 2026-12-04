import StringLiterals

/-! Compare the Rust source reader, raw stdout, portable String transport and
malformed literal diagnostics against the Lean lexer used in the editor. -/
open Risp.Strings

private def runRisp (args : Array String) := IO.Process.output {
  cmd := "target/debug/risp"
  args := args
}

private def expectOutput (args : Array String) (expected : String) : IO Unit := do
  let run ← runRisp args
  unless run.exitCode == 0 && run.stdout == expected && run.stderr.isEmpty do
    throw <| IO.userError s!"unexpected result for {args}: {repr run.stdout}, {repr run.stderr}"

def main : IO Unit := do
  let controls := String.ofList ((List.range 160).filterMap fun n =>
    if n < 32 || 127 ≤ n then some (Char.ofNat n) else none)
  let canonical := ["", "Hello, world!", "  quote: \" slash: \\", "x;() (print \"extra\")",
    "one\ntwo\r\nthree\t", "世界 🦀", controls,
    String.ofList [Char.ofNat 0xd7ff, Char.ofNat 0xe000, Char.ofNat 0x10ffff]]
  let spellings := canonical.map encode ++ ["\"\\u{00000a}\\u{00AF}\"", "\"\\u{1F980}\""]
  let broken := ["\"unterminated", "\"\\q\"", "\"\\u{}\"", "\"\\u{D800}\"", "\"\\u{110000}\"",
    "\"\\u{0000000}\"", "\"\\u{ff\"", "\"raw\nnewline\"", "\"raw\u0000nul\""]
  IO.FS.withTempFile fun _ path => do
    for literal in spellings do
      let some s := decode literal | throw <| IO.userError s!"Lean rejected fixture {repr literal}"
      let canonicalOutput := "(string " ++ encode s ++ ")\n"
      let program := "(def text () () String " ++ literal ++ ")\n" ++
        "(def echo () ((s String)) String s)\n(def greet () () Unit (print " ++ literal ++ "))"
      IO.FS.writeFile path program
      let call := #["run",path.toString]
      expectOutput (call ++ #["text"]) canonicalOutput
      expectOutput (call ++ #["echo","(string " ++ literal ++ ")"]) canonicalOutput
      expectOutput (call ++ #["greet"]) (s ++ "\n")
    for literal in broken do
      unless (decode literal).isNone do
        throw <| IO.userError s!"expected Lean rejection of {repr literal}"
      IO.FS.writeFile path ("(def text () () String " ++ literal ++ ")")
      let run ← runRisp #["check",path.toString]
      unless run.exitCode != 0 && run.stdout.isEmpty && run.stderr.startsWith "ReadError" do
        throw <| IO.userError s!"expected Rust ReadError for {repr literal}, got {repr run.stderr}"
  IO.println s!"Lean and Rust agree on {spellings.length} string spellings in source, host transport and stdout, and {broken.length} malformed literals."
