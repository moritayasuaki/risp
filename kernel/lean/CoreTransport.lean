import CoreMachine

namespace Risp.Core.Driver
open Risp.LastUse.Front (Tree identifier readBytes)
open Risp.Host (Input HostDatum)

def invalid {α} : Except String α := .error "InterfaceError: invalid portable request"

private def one (s : String) : Except String Tree := do
  let .ok [t] := readBytes s.toUTF8 | invalid
  return t

private def bit : Tree → Except String Bool
  | .atom "#t" _ => return true
  | .atom "#f" _ => return false
  | _ => invalid

private def symbol : Tree → Except String String
  | .atom s _ => if identifier s then return s else invalid
  | _ => invalid

private partial def datum : Tree → Except String HostDatum
  | .atom "nil" _ => return .nil
  | .seq [.atom "num" _,.num n ..] _ => return .word n
  | .seq [.atom "bool" _,b] _ => do return .boolean (← bit b)
  | .seq [.atom "sym" _,s] _ => do return .symbol (← symbol s)
  | .seq [.atom "cons" _,a,b] _ => do return .cons (← datum a) (← datum b)
  | _ => invalid

private partial def value : Tree → Except String Input
  | .atom "unit" _ => return .unit
  | .seq [.atom "word" _,.num n ..] _ => return .word n
  | .seq [.atom "boolean" _,b] _ => do return .boolean (← bit b)
  | .seq [.atom "symbol" _,s] _ => do return .symbol (← symbol s)
  | .seq [.atom "datum" _,d] _ => do return .datum (← datum d)
  | .seq [.atom "pair" _,a,b] _ => do return .pair (← value a) (← value b)
  | _ => invalid

private def booleanText (b : Bool) := if b then "#t" else "#f"
private def renderDatum : HostDatum → String
  | .nil => "nil"
  | .boolean b => s!"(bool {booleanText b})"
  | .word n => s!"(num {n})"
  | .symbol s => s!"(sym {s})"
  | .cons a b => s!"(cons {renderDatum a} {renderDatum b})"

def render : Input → String
  | .unit => "unit"
  | .boolean b => s!"(boolean {booleanText b})"
  | .word n => s!"(word {n})"
  | .symbol s => s!"(symbol {s})"
  | .datum d => s!"(datum {renderDatum d})"
  | .pair l r => s!"(pair {render l} {render r})"

def options : List String → Except String (List Ty × List Input × Option Nat)
  | [] => return ([],[],none)
  | "--type"::t::rest => do
    let .ok ty := Source.readType [] (← one t) | invalid
    let (ts,args,steps) ← options rest
    return (ty::ts,args,steps)
  | "--steps"::n::rest => do
    let some k := n.toNat? | invalid
    let (ts,args,none) ← options rest | invalid
    return (ts,args,some k)
  | arg::rest => do
    let x ← value (← one arg)
    let (ts,args,steps) ← options rest
    return (ts,x::args,steps)

end Risp.Core.Driver
