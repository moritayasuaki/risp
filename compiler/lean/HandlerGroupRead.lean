import HandlerGroupSyntax
import ContSubstitution

/-! The validator resolves all signatures before checking a single body.
The resulting call graph may contain self edges and arbitrary cycles.
Each lifted function starts with fresh local numbers for its captures
and parameters. Capturing a String moves it, while a function value
can be passed on and invoked again. -/
namespace Risp.HandlerGroup
open IOReader (Tree)
open IOFront (Ty)

private abbrev Bounds := List (String × Bool)

private structure Header where
  name : String
  generics : Bounds
  params : List (String × Ty)
  result : Ty
  body : Tree

private structure Context where
  headers : List Header
  ops : List Operation

private def ty (gs : Bounds) : Tree → Except String Ty
  | .atom "Unit" _ => pure .unit
  | .atom "U32" _ => pure .word
  | .atom "Bool" _ => pure .boolean
  | .atom "String" _ => pure .str
  | .group [.atom "Fn" _, .group params _, result] _ =>
    return .fnTy (← params.mapM (ty gs)) (← ty gs result)
  | .atom name _ => do
    let some ((_,copy),i) := gs.zipIdx.find? (fun g => g.1.1 == name)
      | throw s!"unknown type {name}"
    return .param i copy
  | _ => throw "expected Unit, U32, Bool, String or Fn"

private def binder (name : String) : Except String Unit :=
  unless HandlerArtifact.validBinder name do throw s!"invalid binder {name}"

private def bounds (vars : List Tree) : Except String Bounds := do
  let gs ← vars.mapM fun
    | .group [.atom n _] _ => do binder n; return (n,false)
    | .group [.atom n _,.atom "Copy" _] _ => do binder n; return (n,true)
    | _ => throw "expected (T) or (T Copy)"
  unless (gs.map Prod.fst).Nodup do throw "duplicate type parameter"
  return gs

private def parameters (gs : Bounds) (args : List Tree) : Except String (List (String × Ty)) := do
  let mut params := []
  for param in args do
    let .group [.atom n _, t] _ := param | throw "expected a named, owned parameter"
    binder n
    if params.any (fun p : String × Ty => p.1 == n) then throw s!"duplicate parameter {n}"
    params := (n, ← ty gs t) :: params
  return params.reverse

private def declarations (forms : List Tree) : Except String Context := do
  let mut headers := []
  let mut ops : List Operation := []
  let mut seen := []
  for t in forms do
    let .group (.atom kind _ :: .atom name _ :: rest) _ := t
      | throw "expected an effect or function declaration"
    binder name
    if seen.contains name then throw s!"duplicate global {name}"
    seen := name :: seen
    match kind,rest with
    | "def", [.group vars _, .group args _, result, body] =>
      let gs ← bounds vars
      headers := Header.mk name gs (← parameters gs args) (← ty gs result) body :: headers
    | "effect", decls =>
      if decls.isEmpty then throw "empty effect declaration"
      for t in decls do
        let .group [.atom op _, .group params _, result] _ := t
          | throw "expected (operation (Input ...) Output)"
        let key := name ++ "." ++ op
        unless LastUse.Front.identifier op && !ops.any (·.key == key) do
          throw s!"invalid operation or duplicate declaration {key}"
        ops := ⟨key,← params.mapM (ty []),← ty [] result⟩ :: ops
    | _,_ => throw "expected a function or effect"
  if headers.isEmpty then throw "no function declarations"
  return ⟨headers.reverse,ops.reverse⟩

private def primitive : String → Option (Op × List Ty × Ty)
  | "add" => some (.add,[.word,.word],.word)
  | "is-zero" => some (.isZero,[.word],.boolean)
  | "format-u32" => some (.format,[.word],.str)
  | "string-concat" => some (.concat,[.str,.str],.str)
  | "string-equal" => some (.equal,[.str,.str],.boolean)
  | "string-tail" => some (.tail,[.str],.str)
  | "print" => some (.print,[.str],.unit)
  | "eprint" => some (.eprint,[.str],.unit)
  | "read-line" => some (.readLine,[],.str)
  | "write-file" => some (.writeFile,[.str,.str],.unit)
  | "read-file" => some (.readFile,[.str],.str)
  | "signal-pending" => some (.signalPending,[],.boolean)
  | _ => none

private abbrev Scope := List (String × Nat × Ty)
private structure State where
  nextId : Nat
  generics : Bounds := []
  moved : List Nat := []
  hasControl : Bool := false

private abbrev Check := StateT State (Except String)
private abbrev Parse := Scope → Tree → Check (Expr × Ty)

private theorem actuals_subst {caller : List (String × Bool)} {values : List Ty}
    (outer : IOFront.validActuals caller values = true)
    {callee : List (String × Bool)} {args : List Ty}
    (ok : IOFront.validActuals callee args = true)
    (scope : ∀ t ∈ args, t.WellScoped caller) :
    IOFront.validActuals callee (args.map (Ty.subst values)) = true := by
  induction callee generalizing args with
  | nil => cases args <;> simp_all [IOFront.validActuals]
  | cons g gs ih =>
    cases args with
    | nil => simp [IOFront.validActuals] at ok
    | cons t ts =>
      simp only [IOFront.validActuals, List.length_cons, beq_iff_eq, Nat.succ.injEq,
        List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ok
      have rest := ih (args := ts) (by simp [IOFront.validActuals,ok.1,ok.2.2])
        (fun x mem => scope x (List.mem_cons_of_mem _ mem))
      have copy : (!g.2 || (Ty.subst values t).copyable) = true := by
        rcases Bool.or_eq_true_iff.mp ok.2.1.2 with no | yes
        · simp [no]
        · simp [IOFront.subst_copy outer t (scope t (by simp)) yes]
      simp only [IOFront.validActuals, List.map_cons, List.length_cons, beq_iff_eq,
        Nat.succ.injEq, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at rest ⊢
      exact ⟨rest.1, ⟨IOFront.subst_data outer t ok.2.1.1, copy⟩, rest.2⟩

/-- A generic recursive edge can forward a caller's type variables. After
instantiating the caller, the callee's arity and Copy bounds still hold,
and its specialized callback signature remains a data type. This step
does not require the caller and callee to share a binder list. -/
theorem specialize_edge {caller callee : List (String × Bool)}
    {values args params : List Ty} {result : Ty} {sig : List Ty × Ty}
    (outer : IOFront.validActuals caller values = true)
    (scope : ∀ t ∈ args, t.WellScoped caller)
    (valid : (Ty.fnTy params result).dataType = true)
    (edge : IOFront.instantiateTypes callee params result args = .ok sig) :
    let actuals := args.map (Ty.subst values)
    IOFront.validActuals callee actuals = true ∧
      ∃ ps r, IOFront.instantiateTypes callee params result actuals = .ok (ps,r) ∧
        (Ty.fnTy ps r).dataType = true := by
  intro actuals
  have ok : IOFront.validActuals callee args = true := by
    cases h : IOFront.validActuals callee args
    · simp [IOFront.instantiateTypes,h,throw,bind,Except.bind] at edge
    · rfl
  have specialized := actuals_subst outer ok scope
  have checked : IOFront.instantiateTypes callee params result actuals =
      .ok (params.map (Ty.subst actuals), Ty.subst actuals result) := by
    simp [actuals,IOFront.instantiateTypes,specialized,pure,Except.pure]
  refine ⟨specialized,_,_,checked,?_⟩
  simp only [Ty.dataType,Bool.and_eq_true] at valid ⊢
  exact IOFront.instantiated_signature valid.1 valid.2 checked

/-- The call's type arguments belong to the caller. Substitute them
simultaneously in the callee's signature before checking actual values.
This works on recursive edges without unfolding the target body. -/
private def signature (ctx : Context) (name : String) (actuals : List Tree) :
    Check (List Ty × List Ty × Ty) := do
  let some h := ctx.headers.find? (·.name == name) | throw s!"unknown function {name}"
  let gs := (← get).generics
  let ts ← StateT.lift (actuals.mapM (ty gs))
  let (params,result) ← StateT.lift
    (IOFront.instantiateTypes h.generics (h.params.map Prod.snd) h.result ts)
  return (ts,params,result)

private def call (ctx : Context) (parse : Parse) (env : Scope)
    (name : String) (actuals args : List Tree) : Check (Expr × Ty) := do
  let (ts,params,result) ← signature ctx name actuals
  let xs ← args.mapM (parse env)
  unless xs.map Prod.snd == params do throw s!"argument mismatch for {name}"
  return (.call name ts (xs.map Prod.fst),result)

private def atom (env : Scope) (s : String) (inspect : Bool) : Check (Expr × Ty) := do
  if s == "#t" || s == "#f" then return (.lit (.boolean (s == "#t")), .boolean)
  if let some n := LastUse.Front.numeral s then
    unless n < 2^32 do throw "literal outside U32"
    return (.lit (.word n.toUInt32), .word)
  let some (i,t) := env.lookup s | throw s!"unbound local {s}"
  let st ← get
  if st.moved.contains i then throw s!"use after move of {s}"
  let moved := if !t.copyable && !inspect then i :: st.moved else st.moved
  set {st with moved}
  return (.localVar i,t)

/-- Find free value uses through nested lambdas and handlers. A let
initializer runs before its new name shadows the previous binding. The
operation arguments and token are bound only inside their own clause. -/
private def freeUses (bound : List String) : Tree → List String
  | .text .. | .group [] _ => []
  | .atom n _ => if bound.contains n then [] else [n]
  | .group [.atom "lambda" _, .group params _, _, body] _ =>
    let names := params.filterMap fun | .group [.atom n _, _] _ => some n | _ => none
    freeUses (names ++ bound) body
  | .group (.atom "fn-val" _ :: _) _ => []
  | .group (.atom "perform" _ :: _ :: args) _ => children bound args
  | .group (.atom "handle" _ :: body :: clauses) _ =>
    freeUses bound body ++ arms bound clauses
  | .group (.atom "begin" _ :: items) _ => blockUses bound items
  | .group (_ :: args) _ => children bound args
where
  arms (bound : List String) : List Tree → List String
    | [] => []
    | .group [_, .group args _, rhs] _ :: rest =>
      let names := args.filterMap fun | .atom n _ => some n | _ => none
      freeUses (names ++ bound) rhs ++ arms bound rest
    | _ :: rest => arms bound rest
  blockUses (bound : List String) : List Tree → List String
    | [] => []
    | .group [.atom "let" _, .atom n _, rhs] _ :: rest
    | .group [.atom "let" _, .atom n _, _, rhs] _ :: rest =>
      freeUses bound rhs ++ blockUses (n :: bound) rest
    | item :: rest => freeUses bound item ++ blockUses bound rest
  children (bound : List String) : List Tree → List String
    | [] => []
    | x :: xs => freeUses bound x ++ children bound xs

private def numbered (params : List (String × Ty)) : Scope :=
  params.zipIdx.map fun ((n,t),i) => (n,i,t)

/-- Check each capture as a value use in the enclosing scope. A free
reference under another lambda or handler crosses both boundaries. -/
private def capture (env : Scope) (names : List String) : Check Scope := do
  let used := names.eraseDups.filterMap fun n => (env.lookup n).map (n, ·)
  let captures := used.mergeSort fun a b => a.2.1 ≤ b.2.1
  for (n,_,t) in captures do
    unless t.ground do throw s!"non-ground capture {n}"
    let _ ← atom env n false
  return captures

private def bindings (captures : Scope) : List (String × Ty) :=
  captures.map fun (n,_,t) => (n,t)

private def lambdaExpr (parse : Parse) (env : Scope) (site : Nat)
    (args : List Tree) (result body : Tree) : Check (Expr × Ty) := do
  let params ← StateT.lift (parameters [] args)
  let r ← StateT.lift (ty [] result)
  let captures ← capture env (freeUses (params.map Prod.fst) body)
  let inner := numbered (bindings captures ++ params)
  let ((value,found),st) ← StateT.lift ((parse inner body).run {nextId := inner.length})
  unless found == r do throw "lambda result type mismatch"
  modify fun outer => {outer with hasControl := outer.hasControl || st.hasControl}
  let ps := params.map Prod.snd
  return (.lambda site (captures.map Prod.snd) ps r value, .fnTy ps r)

/-- Non-final user calls require explicit discard. A dropped expression
still executes and contributes its effects. -/
private def statement (parse : Parse) (env : Scope) : Tree → Check Expr
  | .group [.atom "drop" _,x] _ => return (← parse env x).1
  | t@(.group (.atom op _ :: _) _) => do
    unless ["print","eprint","write-file","perform","handle"].contains op do
      throw "expected a Unit operation or an explicit drop"
    let (e,.unit) ← parse env t | throw "statement must return Unit"
    return e
  | _ => throw "invalid statement"

private def block (parse : Parse) (env : Scope) : List Tree → Check (List Expr × Ty)
  | [] => throw "empty begin"
  | [last] => do
    let (e,t) ← parse env last
    return ([e],t)
  | .group (.atom "let" _ :: .atom n _ :: args) _ :: rest => do
    StateT.lift (binder n)
    let (e,t) ← match args with
      | [rhs] => parse env rhs
      | [ann,rhs] => do
        let pair ← parse env rhs
        unless pair.2 == (← StateT.lift (ty (← get).generics ann)) do throw s!"let type mismatch for {n}"
        pure pair
      | _ => throw "malformed let statement"
    let i := (← get).nextId
    modify fun st => {st with nextId := i+1}
    let (tail,result) ← block parse ((n,i,t)::env) rest
    return ([.letIn i t e (.block tail)],result)
  | t :: rest => do
    let e ← statement parse env t
    let (tail,result) ← block parse env rest
    return (e :: tail,result)

private def isTransfer : Tree → Bool
  | .group (.atom "resume" _ :: _) _
  | .group [.atom "let" _, _, .group (.atom "resume" _ :: _) _] _
  | .group [.atom "let" _, _, _, .group (.atom "resume" _ :: _) _] _ => true
  | _ => false

private def transfer (k : String) : Tree → Except String (Nat × Tree)
  | .group [.atom "resume" _, .atom owner _, reply] site => do
    unless owner == k do throw "expected resume of the current continuation"
    return (site,reply)
  | _ => throw "expected a single (resume k reply)"

/-- The continuation is available only at the transfer. An explicit let
exposes its answer to the rest of the clause, which can transform it. -/
private def split (k : String) (answer : Ty) (body : Tree) :
    Except String (List Tree × Nat × Tree × Option String × List Tree) := do
  let actions ← match body with
    | .group [.atom "begin" _, _] _ => throw "use a bare resume for a single transfer"
    | .group (.atom "begin" _ :: ts) _ => pure ts
    | _ => pure [body]
  let (pre,right) := actions.span fun t => !isTransfer t
  let call :: post := right | throw "expected a single resume"
  if post.any isTransfer then throw "expected a single resume in the handler clause"
  if !post.isEmpty && !answer.ground then throw "a non-tail handler needs a closed answer type"
  if let .group (.atom "let" _ :: .atom n _ :: tailArgs) _ := call then
    binder n
    -- As with ordinary lets, n shadows any earlier binding only in post.
    if answer == .unit then throw "use an unbound resume for a Unit answer"
    let rhs ← match tailArgs with
      | [rhs] => pure rhs
      | [ann,rhs] => do
        unless (← ty [] ann) == answer do throw "resume result type mismatch"
        pure rhs
      | _ => throw "expected let binding of resume"
    if post.isEmpty then throw "missing expression after binding the resume result"
    let (site,reply) ← transfer k rhs
    return (pre,site,reply,some n,post)
  unless answer == .unit || post.isEmpty do throw "bind the non-Unit resume result"
  let (site,reply) ← transfer k call
  return (pre,site,reply,none,post)

private structure Pending where
  op : Operation
  args : List String
  k : String
  captures : Scope
  rhs : Tree

private def pending (ctx : Context) (env : Scope) (clause : Tree) : Check Pending := do
  let .group [.atom key _, .group binders _, rhs] _ := clause
    | throw "expected (Effect.operation (arg ... k) clause)"
  let some op := ctx.ops.find? (·.key == key) | throw s!"unknown operation {key}"
  let names ← binders.mapM fun
    | .atom name _ => do StateT.lift (binder name); return name
    | _ => throw "invalid handler binder"
  unless names.length == op.params.length + 1 do throw s!"wrong handler arity for {key}"
  unless names.Nodup do throw "duplicate handler binder"
  let some k := names.getLast? | throw "expected a continuation"
  let captures ← capture env (freeUses names rhs)
  return ⟨op,names.dropLast,k,captures,rhs⟩

/-- A reply is checked against the selected operation's result. It can
itself make requests, but cannot use or capture the continuation. A
deferred action sees the common answer type of the protected body. -/
private def arm (parse : Parse) (answer : Ty) (p : Pending) : Check Arm := do
  let (pre,site,reply,bound,post) ← StateT.lift (split p.k answer p.rhs)
  let locals := numbered (bindings p.captures ++ p.args.zip p.op.params)
  let prefixBody : Check (List Expr × Expr × Scope) := do
    let before ← pre.mapM (statement parse locals)
    let (value,found) ← parse locals reply
    unless found == p.op.result do throw s!"resume reply type mismatch for {p.op.key}"
    -- A let in the deferred block scopes over every following action.
    -- Its initializer can still consume a value from the prefix.
    let saved ← capture locals (freeUses.blockUses bound.toList post)
    return (before,value,saved)
  let ((before,value,saved),_) ← StateT.lift
    (prefixBody.run {nextId := locals.length + 1})
  let suffixBody : Check (List Expr) := do
    if post.isEmpty then return []
    let savedLocals := numbered (bindings saved)
    let suffix := match bound with
      | none => savedLocals
      | some n => (n,saved.length + 1,answer) :: savedLocals
    let (actions,result) ← block parse suffix post
    unless result == answer do throw "handler suffix result type mismatch"
    return actions
  let (after,_) ← StateT.lift
    (suffixBody.run {nextId := saved.length + 1 + bound.toList.length})
  return .mk p.op site before value after (p.captures.map Prod.snd) (saved.map Prod.snd)

/-- Installing one frame moves all clause captures before the body runs.
Every clause has its own binder scope and one transfer. -/
private def handler (ctx : Context) (parse : Parse) (env : Scope)
    (body : Tree) (clauses : List Tree) : Check (Expr × Ty) := do
  if clauses.isEmpty then throw "expected at least one handler clause"
  let mut seen := []
  let mut pendingArms := []
  for clause in clauses do
    let p ← pending ctx env clause
    if seen.contains p.op.key then throw s!"duplicate handler for {p.op.key}"
    seen := p.op.key :: seen
    pendingArms := p :: pendingArms
  let (protectedBody,answer) ← parse env body
  let arms ← pendingArms.reverse.mapM (arm parse answer)
  modify fun st => {st with hasControl := true}
  return (.handle protectedBody arms answer,answer)

private def expr (ctx : Context) : Nat → Parse
  | 0 => fun _ _ => throw "invalid expression depth"
  | fuel+1 => fun env t => do
    let parse := expr ctx fuel
    match t with
    | .text s _ => return (.lit (.str s), .str)
    | .atom s _ => atom env s false
    | .group [.atom "unit" _] _ => return (.lit .unit, .unit)
    | .group (.atom "fn-val" _ :: .atom name _ :: actuals) _ =>
      let (ts,params,result) ← signature ctx name actuals
      let sig := Ty.fnTy params result
      return (.fnVal name sig ts,sig)
    | .group (.group (.atom "inst" _ :: .atom name _ :: actuals) _ :: args) _ =>
      if actuals.isEmpty then throw "expected explicit type arguments"
      call ctx parse env name actuals args
    | .group [.atom "lambda" _, .group args _, result, body] site =>
      lambdaExpr parse env site args result body
    | .group (.atom "invoke" _ :: target :: args) _ =>
      let (f,.fnTy ps result) ← parse env target | throw "expected function value in invoke"
      let xs ← args.mapM (parse env)
      unless xs.map Prod.snd == ps do throw "argument mismatch for invoke"
      return (.invoke (.fnTy ps result) f (xs.map Prod.fst),result)
    | .group (.atom "perform" _ :: .atom key _ :: args) site =>
      let some op := ctx.ops.find? (·.key == key) | throw s!"unknown operation {key}"
      let xs ← args.mapM (parse env)
      unless xs.map Prod.snd == op.params do
        if op.params == [.str] && xs.length == 1 then throw "operation argument must be String"
        throw s!"operation argument mismatch for {key}"
      modify fun st => {st with hasControl := true}
      return (.perform site op (xs.map Prod.fst),op.result)
    | .group (.atom "handle" _ :: body :: clauses) _ =>
      handler ctx parse env body clauses
    | .group [.atom "if" _, test, yes, no] _ =>
      let (test',.boolean) ← parse env test | throw "expected Bool condition"
      let incoming := (← get).moved
      let (yes',tyYes) ← parse env yes
      let onYes := (← get).moved
      -- Both branches start with the same ownership. Fresh indices keep
      -- increasing across branches, exactly as in the source checker.
      modify fun st => {st with moved := incoming}
      let (no',tyNo) ← parse env no
      modify fun st => {st with moved := (onYes ++ st.moved).eraseDups}
      unless tyYes == tyNo do throw "branch type mismatch"
      return (.branch test' yes' no',tyYes)
    | .group (.atom "begin" _ :: xs) _ =>
      let (es,result) ← block parse env xs
      return (.block es,result)
    | .group (.atom "resume" _ :: _) _ =>
      throw "expected a single resume in a handler clause"
    | .group (.atom name _ :: args) site =>
      if let some (op,types,result) := primitive name then
        let inspect := op == .equal || op == .concat || op == .tail
        let xs ← args.mapM fun x => do
          if let .atom n _ := x then atom env n inspect else parse env x
        unless xs.map Prod.snd == types do throw s!"argument mismatch for {name}"
        return (.op op site (xs.map Prod.fst),result)
      call ctx parse env name [] args
    | _ => throw "unsupported expression"

mutual
  private def height : Tree → Nat
    | .group xs _ => heights xs + 1
    | _ => 1
  private def heights : List Tree → Nat
    | [] => 0
    | t :: ts => max (height t) (heights ts)
end

def read (forms : List Tree) : Except String Module := do
  let ctx ← declarations forms
  let mut defs := []
  let mut control := false
  for h in ctx.headers do
    let env := numbered h.params
    -- This measure decreases along syntax edges only. Recursive calls
    -- resolve signatures and never expand another function body here.
    let ((body,result),st) ← (expr ctx (height h.body) env h.body).run
      {nextId := env.length, generics := h.generics}
    unless result == h.result do throw s!"result mismatch for {h.name}"
    control := control || st.hasControl
    defs := Defn.mk h.name (h.params.map Prod.snd) result body h.generics :: defs
  unless control do throw "expected at least one handler or operation"
  return {defs := defs.reverse, keys := ctx.ops.map (·.key)}

#print axioms specialize_edge
end Risp.HandlerGroup
