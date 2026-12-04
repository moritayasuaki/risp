import CoreGraph
import HostSafety

namespace Risp.Machine

open Risp.Core
open Risp.OwnedStore (Cell atPath replace pack unpack tokens valueTree)
open Risp.CallMachine (Value Label)
open Risp.Stdlib (Datum)

structure Address where
  root : Nat
  fields : List Bool := []
  children : List Bool := []
  deriving Repr, DecidableEq, Inhabited

inductive Local where
  | owner (root : Nat)
  | handle (addr : Address) (unique : Bool)
  deriving Repr

abbrev Locals := List (Nat × Local)

structure Context where
  locals : Locals
  substitution : Subst
  activation : Nat

inductive Operand where
  | value (v : Value)
  | shared (a : Address)

inductive Destination where
  | assign (a : Address)
  | replace (a : Address)

inductive Task where
  | charge (body : Task)
  | hostActual
  | spine (ctx : Context) (term : Term) (roots : List Nat)
  | bindInit (ctx : Context) (term : Term)
  | borrowAddr (ctx : Context) (path : Path) (via : Option String)
  | bindHandle (ctx : Context) (id : Nat) (unique : Bool) (body : Term) (roots : List Nat)
  | view (constants : List Constant) (roots : List Nat)
  | bindViewLocal (rest : List Constant) (roots : List Nat)
  | constant (value : Constant)
  | eval (ctx : Context) (term : Term)
  | primitive (op : Prim)
  | choose (ctx : Context) (left right : Term)
  | bindLocal (ctx : Context) (id : Nat) (body : Term) (roots : List Nat)
  | discardUnit
  | set (dst : Destination)
  | dropValue
  | dispatch (label : Option Label) (arity : Nat)
  | inspect (ctx : Context) (patterns : Patterns) (place : Option Address) (arms : List Term)
  | leave (roots : List Nat)
  | clean (work : List Risp.Cleanup.Tree)

structure State where
  store : List (Nat × Cell) := []
  nextRoot : Nat := 0
  nextToken : Nat := 0
  nextActivation : Nat := 1
  retired : List Nat := []
  operands : List Operand := []
  work : List Task := []

abbrev VM := StateT State (Except String)

private def fault (msg : String) : VM α := throw ("RuntimeFault: " ++ msg)

def schedule (tasks : List Task) : VM Unit :=
  modify fun s => {s with work := tasks ++ s.work}

def push (v : Operand) : VM Unit := modify fun s => {s with operands := v :: s.operands}

def pop : VM Operand := do
  let x::xs := (← get).operands | fault "operand underflow"
  modify fun s => {s with operands := xs}
  return x

def wordValue : VM Value := do
  let .value v ← pop | fault "expected owned value"
  return v

def cell (id : Nat) : VM Cell := do
  let some v := (← get).store.lookup id | fault "dead owner root"
  return v

def update (a : Address) (v : Cell) : VM Cell := do
  unless a.children.isEmpty do fault "cannot write a borrowed datum child"
  let some (out,old) := replace (← cell a.root) v a.fields | fault "invalid destination path"
  modify fun s => {s with store := (a.root,out) :: (s.store.filter (fun row => row.1 != a.root))}
  return old

private def allocRoot (v : Value) : VM Nat := do
  let root := (← get).nextRoot
  modify fun s => {s with nextRoot := root+1, store := (root,pack v) :: s.store}
  return root

private def token : VM Nat := do
  let id := (← get).nextToken
  modify fun s => {s with nextToken := id+1}
  return id

def retire (id : Nat) : VM Unit := do
  if id ∈ (← get).retired then fault "double token retirement"
  modify fun s => {s with retired := id :: s.retired}

def owner (ctx : Context) (p : Path) : VM Address := do
  let some (.owner root) := ctx.locals.lookup p.root | fault "missing owner binding"
  return ⟨root,p.fields,[]⟩

def handle (ctx : Context) (id : Nat) : VM (Address × Bool) := do
  let some (.handle addr unique) := ctx.locals.lookup id | fault "missing handle"
  return (addr,unique)

def descend (d : Datum) : List Bool → Option Datum
  | [] => some d
  | side::rest => match d with
    | .cons _ head tail => descend (if side then tail else head) rest
    | _ => none

def dereference (addr : Address) : VM Value := do
  let some c := atPath (← cell addr.root) addr.fields | fault "invalid field selector"
  let some v := unpack c | fault "incomplete value"
  if addr.children.isEmpty then return v
  let .datum d := v | fault "invalid datum selector"
  let some target := descend d addr.children | fault "selector does not target a cons"
  return .datum target

private def unary (op : Prim) (v : Value) : VM Value := do
  match op,v with
  | .isZero,.word n => return .boolean (n == 0)
  | .toBoolDatum,.boolean b => return .datum (.bool (← token) b)
  | .toNumDatum,.word n => return .datum (.num (← token) n)
  | .toSymDatum,.symbol s => return .datum (.sym (← token) s)
  | _,_ => fault "invalid unary operand"

private def binary (op : Prim) (a b : Value) : VM Value := do
  match op,a,b with
  | .pair ..,l,r => return .pair l r
  | .cons,.datum l,.datum r => return .datum (.cons (← token) l r)
  | .add,.word l,.word r => return .word (l+r)
  | .symbolEqual,.symbol l,.symbol r => return .boolean (l == r)
  | _,_,_ => fault "invalid binary operands"

structure FormalBlock where
  next : Nat
  locals : Locals
  owners : List (Nat × Cell)

/-- Bind formals in source order. Shared operands forward their caller's address;
only an owned operand allocates a fresh root. -/
def formalBlock (start : Nat) : List (Nat × Operand) → FormalBlock
  | [] => ⟨start,[],[]⟩
  | (id,.shared addr)::xs =>
    let tail := formalBlock start xs
    {tail with locals := (id,.handle addr false)::tail.locals}
  | (id,.value v)::xs =>
    let tail := formalBlock (start+1) xs
    {tail with locals := (id,.owner start)::tail.locals,owners := (start,pack v)::tail.owners}

def bindRoots (xs : List (Nat × Operand)) (ctx : Context) : VM (Context × List Nat) := do
  let s ← get
  let block := formalBlock s.nextRoot xs
  let added := block.owners.reverse
  set {s with nextRoot := block.next,store := added ++ s.store}
  return ({ctx with locals := block.locals.reverse ++ ctx.locals},added.map Prod.fst)

def dispatch (m : Module) (target : Option Label) (argc : Nat) : VM Unit := do
  let stack := (← get).operands
  unless argc ≤ stack.length do fault "missing actuals"
  let actuals := (stack.take argc).reverse
  modify fun s => {s with operands := stack.drop argc}
  let label ← match target with
    | some f => pure f
    | none => do
      let .function f ← wordValue | fault "non-function in invoke"
      pure f
  let some f := m.defs.find? (·.label == label.name) | fault "missing callee"
  unless f.sig.params.length = argc && f.sig.vars.length = label.args.length do fault "callee arity"
  let activation := (← get).nextActivation
  modify fun s => {s with nextActivation := activation+1}
  let sub := (f.sig.vars.map Prod.fst).zip label.args
  let (ctx,roots) ← bindRoots ((f.sig.params.map Formal.id).zip actuals) ⟨[],sub,activation⟩
  schedule [.charge (.eval ctx f.body),.leave roots]

/-- Case binders and the selected body are shared by execution and its
preservation proof; a borrowed cons forwards two addresses to its children. -/
def selectArm (ids : Patterns) (borrow : Option Address) (n b w s c : Term) (datum : Datum) :
    Nat × Term × List (Nat × Operand) :=
  match datum with
    | .nil id => (id,n,[])
    | .bool id v => (id,b,[(ids.boolId,.value (.boolean v))])
    | .num id v => (id,w,[(ids.numId,.value (.word v))])
    | .sym id v => (id,s,[(ids.symId,.value (.symbol v))])
    | .cons id left right =>
      let (h,t) := match borrow with
        | none => (Operand.value (.datum left), Operand.value (.datum right))
        | some a => (.shared {a with children := a.children ++ [false]},
                     .shared {a with children := a.children ++ [true]})
      (id,c,[(ids.headId,h),(ids.tailId,t)])

def inspect (ctx : Context) (ids : Patterns) (borrow : Option Address) (arms : List Term) : VM Unit := do
  let [n,b,w,s,c] := arms | fault "missing datum case"
  let v ← match borrow with
    | none => wordValue
    | some a => dereference a
  let .datum datum := v | fault "match needs a datum"
  let (tokenId,body,vars) := selectArm ids borrow n b w s c datum
  if borrow.isNone then retire tokenId
  let (inner,roots) ← bindRoots vars ctx
  schedule [.charge (.eval inner body),.leave roots]

def termsOf : Forest → List Term
  | .nil => []
  | .cons t ts => t :: termsOf ts

private def literalValue : Lit → VM Value
  | .unit => pure .unit
  | .word n => pure (.word n)
  | .bool b => pure (.boolean b)
  | .symbol s => pure (.symbol s)
  | .quoted d => do
    let first := (← get).nextToken
    modify fun s => {s with nextToken := first + d.size}
    return .datum (Risp.Host.decorate first d)

def evaluate (_m : Module) (ctx : Context) (term : Term) : VM Unit := do
  let .node op _ sub := term
  let xs := termsOf sub
  let evals := xs.map (fun t => Task.charge (.eval ctx t))
  match op,xs with
  | .literal lit,[] => push (.value (← literalValue lit))
  | .owner p copy,[] =>
    let a ← owner ctx p
    let v ← dereference a
    unless copy do let _ ← update a .hole
    push (.value v)
  | .prim o,_ => schedule (evals ++ [.primitive o])
  | .branch _,[c,l,r] => schedule [.charge (.eval ctx c),.choose ctx l r]
  | .block _,[body] => schedule [.spine ctx body []]
  | .bind ..,[_,_] | .borrow ..,[_] | .sequence _,[_,_] => schedule [.spine ctx term []]
  | .load id,[] => push (.value (← dereference (← handle ctx id).1))
  | .touch id,[] => let _ ← dereference (← handle ctx id).1; push (.value .unit)
  | .drop _,[v] => schedule [.charge (.eval ctx v),.dropValue]
  | .setRoot id,[v] => schedule [.charge (.eval ctx v),.set (.assign (← owner ctx ⟨id,[]⟩))]
  | .replace p,[v] => schedule [.charge (.eval ctx v),.set (.replace (← owner ctx p))]
  | .write id,[v] =>
    let (a,unique) ← handle ctx id
    unless unique do fault "write through shared handle"
    schedule [.charge (.eval ctx v),.set (.replace a)]
  | .call name types,_ => schedule (evals ++ [.dispatch (some ⟨name,types.map (·.subst ctx.substitution)⟩) xs.length])
  | .pointer name types,[] => push (.value (.function ⟨name,types.map (·.subst ctx.substitution)⟩))
  | .invoke types _,_ => schedule (evals ++ [.dispatch none types.length])
  | .share p,[] => let a ← owner ctx p; let _ ← dereference a; push (.shared a)
  | .reborrow id,[] =>
    let (a,unique) ← handle ctx id
    if unique then fault "forwarded unique descriptor"
    let _ ← dereference a
    push (.shared a)
  | .inspect ids none _,scrut::arms => schedule [.charge (.eval ctx scrut),.inspect ctx ids none arms]
  | .inspect ids (some r) _,arms => schedule [.inspect ctx ids (some (← handle ctx r).1) arms]
  | _,_ => fault "malformed resolved expression"

def withoutRoot (id : Nat) (slots : List (Nat × Cell)) :=
  slots.filter (fun row => row.1 != id)

/-- Detach a whole scope in destruction order before running any destructors. -/
def detachRoots (slots : List (Nat × Cell)) : List Nat → Option (List (Nat × Cell) × List Risp.Cleanup.Tree)
  | [] => some (slots,[])
  | root::rest => do
    let old ← slots.lookup root
    let (live,queue) ← detachRoots (withoutRoot root slots) rest
    return (live,tokens old :: queue)

def perform (m : Module) (task : Task) : VM Unit := do
  match task with
  | .charge task => schedule [task]
  | .hostActual => pure ()
  | .spine ctx term roots =>
    let .node op _ children := term
    match op,termsOf children with
    | .bind id _ _ _,[v,body] => schedule [.charge (.bindInit ctx v),.bindLocal ctx id body roots]
    | .borrow id unique p via _,[body] =>
      schedule [.charge (.borrowAddr ctx p via),.bindHandle ctx id unique body roots]
    | .sequence _,[stmt,next] => schedule [.charge (.eval ctx stmt),.discardUnit,.spine ctx next roots]
    | _,_ => schedule [.charge (.eval ctx term),.leave roots]
  | .bindInit ctx term => schedule [.charge (.eval ctx term)]
  | .borrowAddr ctx p via =>
    let a ← owner ctx p
    let _ ← dereference a
    match via with
    | none => push (.shared a)
    | some name =>
      let some v := m.views.lookup name | fault "unknown view"
      push (.shared {a with fields := a.fields ++ v.projection})
      schedule [.charge (.view v.constants [])]
  | .bindHandle ctx id unique body roots =>
    let .shared a ← pop | fault "view returned a non-address"
    schedule [.spine {ctx with locals := (id,.handle a unique)::ctx.locals} body roots]
  | .view [] roots => schedule [.leave roots]
  | .view (c::cs) roots => schedule [.charge (.constant c),.bindViewLocal cs roots]
  | .bindViewLocal cs roots =>
    let root ← allocRoot (← wordValue)
    schedule [.charge (.view cs (root::roots))]
  | .constant (.literal lit) => push (.value (← literalValue lit))
  | .constant (.pair l r) => schedule [.charge (.constant l),.charge (.constant r),.primitive (.pair l.type r.type)]
  | .eval ctx e => evaluate m ctx e
  | .primitive op =>
    let right ← wordValue
    let v ← if op.interface.1.length = 1 then unary op right else binary op (← wordValue) right
    push (.value v)
  | .choose ctx yes no =>
    let .boolean b ← wordValue | fault "nonboolean branch"
    schedule [.charge (.eval ctx (if b then yes else no))]
  | .bindLocal ctx id body roots =>
    let root ← allocRoot (← wordValue)
    schedule [.spine {ctx with locals := (id,.owner root)::ctx.locals} body (root::roots)]
  | .discardUnit =>
    let .unit ← wordValue | fault "non-unit statement"
  | .dropValue =>
    let v ← wordValue
    schedule [.clean [valueTree v]]
    push (.value .unit)
  | .set address =>
    let rhs ← wordValue
    let a ← match address with
      | .assign a => pure a
      | .replace a => let _ ← dereference a; pure a
    let old ← update a (pack rhs)
    schedule [.clean [tokens old]]
    push (.value .unit)
  | .dispatch label arity => dispatch m label arity
  | .inspect ctx ids a arms => inspect ctx ids a arms
  | .leave roots =>
    let s ← get
    let some (remaining,work) := detachRoots s.store roots | fault "dead owner root"
    set {s with store := remaining, work := .clean work :: s.work}
  | .clean [] => pure ()
  | .clean (w::rest) =>
    let state ← get
    let cleanup : Risp.Cleanup.State := ⟨.hole,[],w::rest,state.retired⟩
    let some after := Risp.Cleanup.clean cleanup | fault "double token retirement"
    set {state with retired := after.retired, work := .clean after.work :: state.work}

/-- A transition can only prepend new work to its suspended continuation. -/
def transition (m : Module) (s : State) : Except String State := do
  let task::tail := s.work | throw "RuntimeFault: step after return"
  let (_,out) ← (perform m task).run {s with work := []}
  return {out with work := out.work ++ tail}

def step (m : Module) : VM Unit := fun s => do return ((),← transition m s)

def returned (s : State) : Option Value :=
  match s.work,s.operands with
  | [],[.value v] => some v
  | _,_ => none

def run (m : Module) : Nat → State → Except String Value
  | 0,s => match returned s with
           | some v => .ok v
           | none => .error "Limit(runtime)"
  | k+1,s => do
    if let some v := returned s then return v
    let (_,s) ← (step m).run s
    run m k s

def hostBacking (a : Risp.Host.Actual) : Nat × Cell :=
  (a.root,(a.backing.map pack).getD .hole)

def hostOperand (a : Risp.Host.Actual) : Operand :=
  match a.arg with
  | .val v => .value v
  | .ref p => .shared ⟨p.root,p.fields,[]⟩

def initial (m : Module) (label : Label) (args : List Risp.Host.Input) : Except String State := do
  let publicNames := m.defs.map (·.label) |>.filter (fun s => Risp.LastUse.Front.identifier s)
  let some (_,actuals) := Risp.Host.decodeRequest m.program.globals publicNames label args
    | throw "InterfaceError: invalid request"
  let backing := actuals.map hostBacking
  let operands := actuals.reverse.map hostOperand
  return { store := backing, nextRoot := actuals.length, nextToken := Risp.Host.width args, operands,
           work := (args.map fun _ => .charge .hostActual) ++ [.dispatch (some label) args.length, .leave (actuals.reverse.map (·.root))]}

end Risp.Machine
