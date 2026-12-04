import CompilerArtifact
import CompilerCalls

open Risp.Core Risp.Compiler

private def verify (args : List String) : IO (Except String (Option String)) := do
  let mode::source::artifact::rest := args
    | return .error "usage: CompilerCheck module SOURCE RUST | calls SOURCE RUST NAME --depth N WORD | predict SOURCE RUST NAME [VALUE]... | return RESIDUAL STDOUT NAME [--type TYPE]... [--steps N] [VALUE]..."
  let bytes ← IO.FS.readBinFile source
  let output ← IO.FS.readFile artifact
  if mode == "module" && rest.isEmpty && bytes == Risp.Core.Library.source.toUTF8 then
    return if Library.accepts Risp.Core.Library.source output then .ok none
      else .error "emitted Rust library differs from the verified translation"
  return Artifact.withSource bytes fun m => do
    match mode,rest with
    | "module",[] =>
      let some expected := constructorModule m | throw "outside the supported translation-validation grammar"
      unless output = expected do throw "emitted Rust module differs from the verified translation"
      return none
    | "predict", name::options =>
      let ([],inputs,none) ← Driver.options options | throw "InterfaceError: predict expects monomorphic arguments"
      return some (← Invocation.predict m output name inputs)
    | "calls", [name,"--depth",limit,raw] =>
      let some depth := limit.toNat? | throw "InterfaceError: expected natural call depth"
      let ([],[.word x],none) ← Driver.options [raw] | throw "InterfaceError: expected one word"
      return some (← Calls.predict m output name x depth)
    | "return", name::options =>
      let (ts,inputs,budget) ← Driver.options options
      Artifact.checkOutput m output ⟨name,ts⟩ inputs (budget.getD 1000000)
      return none
    | _,_ => throw "invalid compiler validation request"

def main (args : List String) : IO UInt32 := do
  match ← verify args with
  | .error msg => IO.eprintln msg; return 1
  | .ok none => IO.println "verified"; return 0
  | .ok (some output) => IO.print output; return 0
