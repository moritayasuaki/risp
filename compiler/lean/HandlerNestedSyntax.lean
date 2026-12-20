import HandlerExtension

/-!
Structured Unit programs with arbitrary nested scopes and sequences. An
operation takes a String and returns Unit. An arm has a unique transfer.
Actions in either part of a clause may perform another request,
including the same key, in the outer scope.
Countdown producers emit their remaining U32 before recurring. The reader
and renderer retain a single loop, regardless of the size of its input.
-/
namespace Risp.HandlerNestedSyntax

open IOReader (Tree)
open HandlerExtension

inductive Kind where
  | print
  | eprint
  | perform (key : String)

structure Action where
  site : Nat
  kind : Kind
  /-- None means the owned payload of the enclosing operation. -/
  value : Option String

structure Clause where
  key : String
  site : Nat
  before : List Action
  /-- An empty suffix means the continuation is resumed in tail position. -/
  after : List Action

structure Producer where
  name : String
  key : String
  site : Nat
  base : Action
  id : Nat := 0

inductive Expr where
  | action (a : Action)
  | countdown (p : Producer) (n : UInt32)
  | block (xs : List Expr)
  | handle (body : Expr) (cl : Clause)

structure Module where
  keys : List String
  body : Expr
  producers : List Producer := []

private def readValue (param : Option String) : Tree → Except String (Option String)
  | .text s _ => pure (some s)
  | .atom s _ => if param == some s then pure none else throw "expected the operation argument"
  | _ => throw "expected a String literal or operation argument"

private def readAction (keys : List String) (param : Option String) : Tree → Except String Action
  | .group [.atom "print" _, x] i => return ⟨i, .print, ← readValue param x⟩
  | .group [.atom "eprint" _, x] i => return ⟨i, .eprint, ← readValue param x⟩
  | .group [.atom "perform" _, .atom op _, x] i => do
    unless keys.contains op do throw s!"unknown operation {op}"
    return ⟨i, .perform op, ← readValue param x⟩
  | _ => throw "expected print, eprint or perform"

private def readClause (keys : List String) (t : Tree) : Except String Clause := do
  let .group [.atom op _, .group [.atom arg _, .atom k _] _, body] _ := t
    | throw "expected (Effect.operation (arg k) clause)"
  unless keys.contains op do throw s!"unknown operation {op}"
  unless HandlerArtifact.validBinder arg && HandlerArtifact.validBinder k && arg != k do
    throw "invalid handler binders"
  let actions ← match body with
    | .group [.atom "begin" _, _] _ => throw "use a bare resume for a single transfer"
    | .group (.atom "begin" _ :: xs) _ => pure xs
    | _ => pure [body]
  let (left, right) := actions.span fun a => match a with
    | .group (.atom "resume" _ :: _) _ => false
    | _ => true
  let .group [.atom "resume" _, .atom token _, .group [.atom "unit" _] _] i :: rest := right
    | throw "expected a single (resume k (unit))"
  unless token == k do throw "expected resume of the current continuation"
  let pre ← left.mapM (readAction keys (some arg))
  let post ← rest.mapM (readAction keys (some arg))
  unless (pre ++ post).countP (·.value.isNone) ≤ 1 do throw "reused operation payload"
  return ⟨op, i, pre, post⟩

private def readProducer (id : Nat) (t : Tree) : Except String Producer := do
  let .group [.atom "def" _, .atom name _, .group [] _,
      .group [.group [.atom n _, .atom "U32" _] _] _, .atom "Unit" _,
      .group [.atom "if" _, .group [.atom "is-zero" _, .atom tested _] _, base,
        .group [.atom "begin" _,
          .group [.atom "perform" _, .atom key _,
            .group [.atom "format-u32" _, .atom printed _] _] site,
          .group [.atom recur _, .group [.atom "add" _, .atom arg _,
            .atom "4294967295" _] _] _] _] _] _ := t
    | throw "invalid countdown declaration"
  unless HandlerArtifact.validBinder name && HandlerArtifact.validBinder n &&
      name == recur && n == tested && n == printed && n == arg do
    throw "invalid countdown binding or decrease"
  -- No operation keys or local variables in the base case.
  return ⟨name, key, site, ← readAction [] none base, id⟩

mutual
  private def readExpr (keys : List String) (ps : List Producer) : Tree → Except String Expr
    | .group [.atom "handle" _, body, clause] _ =>
      return .handle (← readExpr keys ps body) (← readClause keys clause)
    | .group (.atom "begin" _ :: xs) _ => do
      if xs.isEmpty then throw "empty sequence"
      return .block (← readBlock keys ps xs)
    | .group [.atom name _, .atom value _] _ => do
      let some p := ps.find? (·.name == name) | throw "unknown countdown producer"
      let some n := LastUse.Front.numeral value | throw "expected a U32 countdown argument"
      unless n < 2^32 do throw "countdown argument out of range"
      return .countdown p n.toUInt32
    | t => return .action (← readAction keys none t)
  private def readBlock (keys : List String) (ps : List Producer) : List Tree → Except String (List Expr)
    | [] => pure []
    | [t] => return [← readExpr keys ps t]
    | .group [.atom "drop" _, t] _ :: ts =>
      return (← readExpr keys ps t) :: (← readBlock keys ps ts)
    | t :: ts => do
      let e ← readExpr keys ps t
      match e with
      | .countdown .. | .block .. => throw "expected drop around a non-final call or block"
      | _ => return e :: (← readBlock keys ps ts)
end

/- Handler bodies occur before their clauses in the source. Visit each body
before allocating the lifted prefix and optional suffix of its clause. -/
mutual
  private def clauses : Expr → List Clause
    | .action _ | .countdown .. => []
    | .block xs => blockClauses xs
    | .handle body cl => clauses body ++ [cl]
  private def blockClauses : List Expr → List Clause
    | [] => []
    | x :: xs => clauses x ++ blockClauses xs
end

def read (forms : List Tree) : Except String Module := do
  let some (.group [.atom "def" _, .atom "main" _, .group [] _, .group [] _,
    .atom "Unit" _, body] _) := forms.getLast? | throw "expected a nullary Unit main"
  let mut keys : List String := []
  let mut producers : List Producer := []
  let mut names := ["main"]
  for form in forms.dropLast do
    if let .group (.atom "def" _ :: _) _ := form then
      let p ← readProducer producers.length form
      if names.contains p.name then throw "duplicate countdown declaration"
      names := p.name :: names
      producers := p :: producers
      continue
    let .group (.atom "effect" _ :: .atom family _ :: decls) _ := form
      | throw "expected an effect or countdown declaration before main"
    unless HandlerArtifact.validBinder family && !names.contains family && !decls.isEmpty do
      throw "invalid or duplicate effect"
    names := family :: names
    for decl in decls do
      let .group [.atom op _, .group [.atom "String" _] _, .atom "Unit" _] _ := decl
        | throw "expected (operation (String) Unit)"
      let key := family ++ "." ++ op
      unless LastUse.Front.identifier op && !keys.contains key do throw "invalid or duplicate operation"
      keys := key :: keys
  for p in producers do
    unless keys.contains p.key do throw s!"unknown operation {p.key}"
  let expr ← readExpr keys producers body
  if (clauses expr).isEmpty then throw "expected at least one handler"
  return ⟨keys, expr, producers.reverse⟩

/- Frame slots are numbered at first use in emitted code. Host calls and
closure allocation share one temporary counter across all functions. -/
abbrev Render := StateT (List String) Emit

def slot (key : String) : Render Nat := do
  let names ← get
  let index := names.idxOf key
  if index == names.length then set (names ++ [key])
  return index

def performCall (key value : String) : Render String := do
  let id ← slot key
  let t ← liftM temp
  return "{ " ++ s!"let {t} = {value}; host.perform(\"{key}\", |frame| frame.op{id}.clone(), " ++
    s!"|handler, k, host| handler({t}, k, host))? " ++ "}"

private def emitAction (a : Action) : Render String := do
  let value ← match a.value with
    | some s => liftM (stringLit s)
    | none => pure "x0"
  match a.kind with
  | .print => liftM (hostCall "print" "print" a.site [value])
  | .eprint => liftM (hostCall "eprint" "eprint" a.site [value])
  | .perform key => performCall key value

def handlerTy :=
  "std::rc::Rc<dyn Fn(String, Continuation<(), ()>, &mut ControlRun<'_>) -> std::io::Result<()>>"

private def actionTy := "std::rc::Rc<dyn Fn((), &mut ControlRun<'_>) -> std::io::Result<()>>"

def block (items : List String) : Render String := do
  let some last := items.getLast? | throw "empty block"
  let lines := items.dropLast.map fun s => "std::mem::drop(" ++ s ++ ");"
  return "{\n    " ++ "\n    ".intercalate (lines ++ [last]) ++ "\n}"

private def emitProducer (p : Producer) : Render String := do
  let base ← emitAction p.base
  let visit ← performCall p.key "{ let a0 = x0; a0.to_string() }"
  let step ← block [visit, "{ next = (add32(x0, 4294967295u32),); continue 'recur }"]
  return s!"\nfn g{p.id}(x0: u32, host: &mut ControlRun<'_>) -> std::io::Result<()> " ++
    "{\n    let mut next = (x0,);\n    'recur: loop { let (x0,) = next; break 'recur " ++
    "Ok(if (is_zero(x0)) { " ++ base ++ " } else { " ++ step ++ " }); }\n}\n"

private def captures (cl : Clause) := cl.after.any (·.value.isNone)

private def emitPost (cl : Clause) (id : Nat) : Render String := do
  let types := if captures cl then ["String"] else []
  let body ← block (s!"x{types.length}" :: (← cl.after.mapM emitAction))
  return HandlerArtifact.function id (types ++ ["()"]) "()" body

private def emitPre (cl : Clause) (id : Nat) : Render String := do
  let lines ← cl.before.mapM emitAction
  let call := "(x1).resume((), host)?"
  let body ← if cl.after.isEmpty then
      if lines.isEmpty then pure call else block (lines ++ [call])
    else do
      let result ← liftM temp
      let fn ← liftM (closure actionTy (id+1) 1 (if captures cl then ["x0"] else []))
      let transfer := "{ " ++ s!"let {result} = {call}; let action = {fn}; " ++
        s!"host.defer(action)?; {result}" ++ " }"
      block (lines ++ [transfer])
  return HandlerArtifact.function id ["String","Continuation<(), ()>"] "()" body

mutual
  private def emitExpr (ids : List (Nat × Nat)) : Expr → Render String
    | .action a => emitAction a
    | .countdown p n => return s!"g{p.id}({n}u32, host)?"
    | .block xs => do block (← emitBlock ids xs)
    | .handle body cl => do
      let some id := ids.lookup cl.site | throw "missing clause function"
      let index ← slot cl.key
      let callback ← liftM (closure handlerTy id 2 [])
      let inner ← emitExpr ids body
      return "{ let frame = HandlerFrame { " ++ s!"op{index}: Some({callback}), " ++
        "..Default::default() }; host.handle(frame, |host| Ok(" ++ inner ++ "))? }"
  private def emitBlock (ids : List (Nat × Nat)) : List Expr → Render (List String)
    | [] => pure []
    | x :: xs => return (← emitExpr ids x) :: (← emitBlock ids xs)
end

/-- Each non-tail clause introduces a suffix label first and a prefix label
second. Tail clauses have only a prefix and no deferred registration.
Labels sort lexically, while function IDs follow the source byte offsets.
The order first diverges from numeric label order at #lambda10. -/
private def functions (m : Module) (arms : List Clause) : Render String := do
  let mut ids := []
  let mut lifts := []
  let mainId := m.producers.length
  let mut label := mainId
  for cl in arms do
    let id := label + 1
    ids := (cl.site,id) :: ids
    unless cl.after.isEmpty do
      lifts := (toString label, emitPost cl (id+1)) :: lifts
      label := label + 1
    lifts := (toString label, emitPre cl id) :: lifts
    label := label + 1
  let lifted ← (lifts.mergeSort fun a b => a.fst ≤ b.fst).mapM Prod.snd
  let main : Render String := do
    return HandlerArtifact.function mainId [] "()" (← emitExpr ids m.body)
  let named := ("main", main) :: m.producers.map fun p => (p.name, emitProducer p)
  let ordinary ← (named.mergeSort fun a b => a.fst ≤ b.fst).mapM Prod.snd
  return String.join (lifted ++ ordinary)

def frame (keys : List String) (deferred : Bool) : String :=
  let fields := keys.zipIdx.mergeSort fun a b => a.fst ≤ b.fst
  "\n#[derive(Default)]\nstruct HandlerFrame {\n    outer: Option<std::rc::Rc<HandlerFrame>>,\n" ++
    (if deferred then "    after: Option<Answers>,\n" else "") ++
    String.join (fields.map fun (_,i) => s!"    op{i}: Option<{handlerTy}>,\n") ++ "}\n"

def render (kind : HandlerArtifact.Artifact) (m : Module) : Except String String := do
  let arms := clauses m.body
  let deferred := arms.any fun cl => !cl.after.isEmpty
  let runtime := if deferred then deepRuntime else HandlerArtifact.runtime
  let ((fns,slots),_) ← ((functions m arms).run []).run 0
  let main ← match kind with
    | .module => pure ""
    | .script => scriptWrapper m.producers.length
  return HandlerArtifact.support ++ runtime ++ fns ++ frame slots deferred ++ main

end Risp.HandlerNestedSyntax
