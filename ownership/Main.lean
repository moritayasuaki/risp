import Trace
import CoreReader

namespace Risp.LastUse.Front

structure Env where
  root : String
  handle : Option String := none
  locals : List String := []

def Env.newName (e : Env) (name : String) : Except String Unit := do
  unless validBinder name do throw "FrontError: invalid binder"
  if name == e.root || some name == e.handle || e.locals.contains name then
    throw "OutsideFragment: shadowing"

partial def expression (e : Env) (t : Tree) (code : Array (Nat × Op)) : Except String (Array (Nat × Op)) := do
  match t with
  | .num n pos _ => return code.push (pos,.literal n)
  | .atom s pos =>
    if s == e.root then return code.push (pos,.root)
    if let some n := e.locals.idxOf? s then return code.push (pos,.slot n)
    if s == "#t" || s == "#f" then throw "OutsideFragment: Boolean expression"
    throw s!"FrontError: unknown word {s}"
  | .seq [.atom "load" _, .atom r _] pos =>
    unless e.handle == some r do throw "FrontError: unknown handle"
    return code.push (pos,.read)
  | .seq [.atom "add" _, a, b] pos =>
    let left ← expression e a code
    return (← expression e b left).push (pos,.add)
  | _ => throw "OutsideFragment: expected a word expression"

def statement (e : Env) (t : Tree) (code : Array (Nat × Op)) : Except String (Env × Array (Nat × Op)) := do
  match t with
  | .seq [.atom "borrow" _, .atom r _, .atom "shared" _, .atom x _] pos =>
    unless x == e.root && e.handle.isNone do throw "OutsideFragment: expected one root and one loan"
    e.newName r
    return ({e with handle := some r}, code.push (pos,.borrow))
  | .seq [.atom "let" _, .atom n _, .atom "U32" _, rhs] pos =>
    let code ← expression e rhs code
    e.newName n
    return ({e with locals := e.locals ++ [n]}, code.push (pos,.bind))
  | .seq [.atom "assign-root" _, .atom x _, rhs] pos =>
    unless x == e.root do throw "OutsideFragment: expected the mutable root"
    return (e, (← expression e rhs code).push (pos,.write))
  | .seq [.atom "touch" _, .atom r _] pos =>
    unless e.handle == some r do throw "FrontError: unknown handle"
    return (e, code.push (pos,.touch))
  | _ => throw "OutsideFragment: unsupported statement"

def resolve : List Tree → Except String (String × UInt32 × List (Nat × Op))
  | [.seq [.atom "def" _, .atom f _, .seq [] _, .seq [] _, .atom "U32" _,
      .seq (.atom "begin" _ :: .seq [.atom "let-mut" _, .atom x _, .atom "U32" _, .num w _ _] _ :: body) _] _] => do
    unless validBinder f && validBinder x do throw "FrontError: invalid binder"
    let result :: stmts := body.reverse | throw "OutsideFragment: missing result"
    let mut e : Env := ⟨x, none, []⟩
    let mut code := #[]
    for stmt in stmts.reverse do
      let (next, compiled) ← statement e stmt code
      e := next
      code := compiled
    return (f, w, (← expression e result code).toList)
  | _ => throw "OutsideFragment: expected one nullary U32 definition"

structure Prepared where
  name : String
  initial : UInt32
  instructions : List Trace.Located
  checked : accepted (instructions.map Prod.snd) = true

def prepare (source : ByteArray) : Except String Prepared := do
  let (f,w,locations) ← resolve (← readBytes source)
  if checked : accepted (locations.map Prod.snd) then
    return ⟨f,w,locations,checked⟩
  else throw "StaticError: ownership or word stack check failed"

theorem prepared_safe (p : Prepared) :
    ∃ w, execute (p.instructions.map Prod.snd) {word := p.initial} = some w :=
  last_use_safety _ _ p.checked

def run (source : ByteArray) : Except String UInt32 := do
  let p ← prepare source
  let some result := execute (p.instructions.map Prod.snd) {word := p.initial}
    | throw "Fault: illegal access"
  return result

def validateTrace (source : ByteArray) (text : String) (isPrefix : Bool) : Except String Unit := do
  let p ← prepare source
  let request :: record := (text.trimAsciiEnd.toString.splitOn "\n")
    | throw "TraceError: missing request"
  unless request == s!"(request {p.name} () ())" do throw "TraceError: unexpected request"
  unless Trace.validate p.name p.initial p.instructions record isPrefix do
    throw "TraceError: submitted events or return differ from legal execution"

end Risp.LastUse.Front

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    match Risp.LastUse.Front.run (← IO.FS.readBinFile file) with
    | .ok w => IO.println w; return 0
    | .error msg => IO.eprintln msg; return 1
  | [mode,file,trace] =>
    unless mode == "--validate-trace" || mode == "--validate-prefix" do return 2
    match Risp.LastUse.Front.validateTrace (← IO.FS.readBinFile file) (← IO.FS.readFile trace)
        (mode == "--validate-prefix") with
    | .ok () => IO.println "Valid"; return 0
    | .error msg => IO.eprintln msg; return 1
  | _ => IO.eprintln "usage: ownershipCheck FILE | --validate-trace|--validate-prefix FILE TRACE"; return 2
