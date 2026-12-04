import CoreTransport
import CoreReplay
import MachinePrefixes

namespace Risp.Core.Driver
open Risp.LastUse.Front (Tree identifier readBytes)
open Risp.Host (Input HostDatum)

private def word (s : String) : Except String UInt32 := do
  let some n := s.toNat? | invalid
  unless n < 2^32 do invalid
  return n.toUInt32

def observe (module : Module) (args : List String) : Except String String := do
  match args with
  | [] =>
    let names := module.defs.map (·.label) |>.filter (!·.startsWith "#")
    return "Ready (" ++ String.intercalate " " names ++ ")"
  | ["replay",name,n,k] =>
    let w ← Risp.Machine.Canonical.replayWord module name (← word n) (← word k).toNat 100000
    return render (.word w)
  | "certify"::name::rest =>
    let (ts,args,steps) ← options rest
    let some budget := steps | throw "InterfaceError: certify requires --steps N"
    let cert ← Risp.Machine.Prefix.certify module ⟨name,ts⟩ args budget
    match cert.ending with
    | .pending _ => return s!"(prefix {cert.span.steps})"
    | .done v _ _ =>
      let some out := Risp.Host.encode v | invalid
      return s!"(return {cert.span.steps} {render out})"
  | "run"::name::rest =>
    let (ts,args,steps) ← options rest
    let start ← Risp.Machine.initial module ⟨name,ts⟩ args
    let v ← Risp.Machine.run module (steps.getD 1000000) start
    let some out := Risp.Host.encode v | invalid
    return render out
  | _ => throw "usage: coreCheck FILE [run NAME [--type TYPE] [--steps N] [ARG...] | certify NAME --steps N [ARG...] | replay NAME WORD HEIGHT]"

end Risp.Core.Driver

def main (args : List String) : IO UInt32 := do
  let file::options := args | IO.eprintln "usage: coreCheck FILE [run|certify|replay ...]"; return 2
  let bytes ← IO.FS.readBinFile file
  let checked ← match Risp.Core.Graph.prepare bytes with
    | .error msg => IO.eprintln msg; return 1
    | .ok result => pure result
  let module := checked.source.image
  if options == ["batch"] then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let args := (line.trimAscii.toString.splitOn "\t")
      match Risp.Core.Driver.observe module args with
      | .ok out => IO.println out
      | .error msg => IO.println msg
    return 0
  match Risp.Core.Driver.observe module options with
  | .error msg => IO.eprintln msg; return 1
  | .ok out => IO.println out; return 0
