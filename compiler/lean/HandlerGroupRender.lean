import HandlerGroupSyntax
import HandlerNestedSyntax

/-!
Independent Rust renderer for recursive handler modules. Source traversal
assigns global identifiers before any bodies are rendered. Recursive calls
look up an identifier and never invoke the renderer on the callee.
-/
namespace Risp.HandlerGroup

open HandlerExtension (temp closure)
open IOFront (Ty)

private inductive Item where
  | named (f : Defn)
  | clause (site : Nat) (op : Operation) (before : List Expr) (reply : Expr) (postDistance : Option Nat)
      (captures : List Ty) (saved : List (Nat × Ty)) (answer : Ty)
  | action (after : List Expr) (saved : List Ty) (answer : Ty)

private abbrev Job := String × Item
private abbrev Entry := Job × Nat

/- Global IDs follow the start offsets of function bodies. Lifted labels
follow *completion* of checking each body. Hence the action has a smaller
label but a larger ID than the clause, with any lifts in the prefix between
their IDs. The count k tracks the bodies completed so far. -/
mutual
  private def collect (k : Nat) : Expr → List Job
    | .lit _ | .localVar _ | .fnVal .. => []
    | .op _ _ xs | .call _ _ xs | .block xs | .perform _ _ xs => collectList k xs
    | .invoke _ target args =>
      let callee := collect k target
      callee ++ collectList (k + callee.length) args
    | .lambda site caps params result body =>
      -- A lambda is ordered by its compiler label, but the proof looks
      -- it up by the stable lexical name derived from the source site.
      let inner := collect k body
      let f : Defn := ⟨lambdaName site, caps.map Prod.snd ++ params, result, body, []⟩
      (s!"#lambda{k + inner.length}", .named f) :: inner
    | .branch test yes no =>
      let t := collect k test
      let y := collect (k + t.length) yes
      t ++ y ++ collect (k + t.length + y.length) no
    | .letIn _ _ rhs rest =>
      let x := collect k rhs
      x ++ collect (k + x.length) rest
    | .handle body arms answer =>
      let inner := collect k body
      inner ++ collectArms (k + inner.length) answer arms
  private def collectArm (k : Nat) (answer : Ty) : Arm → List Job
    | .mk op site before reply after captures saved =>
      let pre := collectList k before
      let value := collect (k + pre.length) reply
      let post := collectList (k + pre.length + value.length) after
      let tag := k + pre.length + value.length + post.length
      let action := if after.isEmpty then [] else
        [(s!"#lambda{tag}", Item.action after (saved.map Prod.snd) answer)]
      let distance := if after.isEmpty then none else some (1 + pre.length)
      let clause := Item.clause site op before reply distance (captures.map Prod.snd) saved answer
      -- The action starts at the resume statement, before any lambda in its
      -- reply. Those lambdas finish checking before the action is lifted.
      [(s!"#lambda{tag + action.length}",clause)] ++ pre ++ action ++ value ++ post
  private def collectArms (k : Nat) (answer : Ty) : List Arm → List Job
    | [] => []
    | a :: more =>
      let h := collectArm k answer a
      h ++ collectArms (k + h.length) answer more
  private def collectList (k : Nat) : List Expr → List Job
    | [] => []
    | x :: xs =>
      let h := collect k x
      h ++ collectList (k + h.length) xs
end

private def declarations (k : Nat) : List Defn → List Job
  | [] => []
  | f :: fs =>
    let inner := collect k f.body
    (f.name,.named f) :: (inner ++ declarations (k + inner.length + 1) fs)

private def source : Job → Option Defn
  | (_,.named f) => some f
  | _ => none

private def named (items : List Entry) : List (String × Nat) :=
  items.filterMap fun (job,id) => (source job).map (fun f => (f.name,id))

private structure Layout where
  items : List Entry
  named : List (String × Nat)
  clauses : List (Nat × Nat)
  deferred : Bool
  /-- Rc function values and Copy-bounded parameters clone on read. -/
  cloned : List Nat

private def layout (m : Module) : Layout :=
  let items := (declarations 0 m.defs).zipIdx
  let clauses := items.filterMap fun
    | ((_, .clause site ..),id) => some (site,id)
    | _ => none
  let deferred := items.any fun
    | ((_, .action ..),_) => true
    | _ => false
  ⟨items, named items, clauses, deferred, []⟩

private def body (items : List Entry) (id : Nat) : Option Defn :=
  (items.find? (·.2 == id)).bind fun entry => source entry.1

/-- The table consulted by emitted calls, including calls under handlers. -/
def globalId (m : Module) (name : String) := (layout m).named.lookup name

/-- The named body at an emitted global number. Lifted clauses and actions
share the numbering but cannot be called by source name. -/
def globalBody (m : Module) (id : Nat) := body (layout m).items id

mutual
  private theorem collect_source (k : Nat) (x : Expr) :
      (collect k x).filterMap source = lifted x := by
    cases x <;> simp [collect, lifted, collect_source, collectList_source, collectArms_source, source]
  private theorem collectArm_source (k : Nat) (answer : Ty) (a : Arm) :
      (collectArm k answer a).filterMap source = liftedArm a := by
    cases a with
    | mk _ _ _ _ after _ _ =>
      cases h : after.isEmpty <;>
        simp [collectArm, h, liftedArm, collect_source, collectList_source, source]
  private theorem collectArms_source (k : Nat) (answer : Ty) (arms : List Arm) :
      (collectArms k answer arms).filterMap source = liftedArms arms := by
    cases arms <;> simp [collectArms, liftedArms, collectArm_source, collectArms_source]
  private theorem collectList_source (k : Nat) (xs : List Expr) :
      (collectList k xs).filterMap source = liftedList xs := by
    cases xs <;> simp [collectList, liftedList, collect_source, collectList_source]
end

private theorem declarations_source (k : Nat) (fs : List Defn) :
    (declarations k fs).filterMap source = definitions fs := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih => simp [declarations, definitions, collect_source, ih, source]

private theorem resolve (jobs : List Job) (base : Nat) (name : String) :
    let items := jobs.zipIdx base
    let found := (jobs.filterMap source).find? (·.name == name)
    match (named items).lookup name with
    | none => found = none
    | some id => base ≤ id ∧ ∃ f, body items id = some f ∧ found = some f := by
  dsimp only
  induction jobs generalizing base with
  | nil => rfl
  | cons job jobs ih =>
    have step :
        let items := jobs.zipIdx (base+1)
        let found := (jobs.filterMap source).find? (·.name == name)
        match (named items).lookup name with
        | none => found = none
        | some id => base ≤ id ∧ ∃ f, body ((job,base) :: items) id = some f ∧ found = some f := by
      specialize ih (base+1)
      dsimp only
      cases h : (named (jobs.zipIdx (base+1))).lookup name with
      | none => rw [h] at ih; exact ih
      | some id =>
        rw [h] at ih
        obtain ⟨le,f,eq,hit⟩ := ih
        have ne : base ≠ id := by omega
        exact ⟨by omega,f,by simpa [body, ne] using eq,hit⟩
    cases h : source job with
    | none => simpa [named, h] using step
    | some f =>
      by_cases eq : name = f.name
      · simp [named, h, eq, body]
      · simpa [named, h, List.lookup_cons, beq_eq_false_iff_ne.mpr eq, Ne.symm eq] using step

/-- Every assigned ID points to an actual named body. Unresolved names have
no lexical definition. -/
theorem global_resolution (m : Module) (name : String) :
    match globalId m name with
    | none => m.functions.find? (·.name == name) = none
    | some i => ∃ f, globalBody m i = some f ∧ m.functions.find? (·.name == name) = some f := by
  have h := resolve (declarations 0 m.defs) 0 name
  dsimp only at h
  rw [declarations_source] at h
  unfold globalId globalBody layout Module.functions
  dsimp only
  split at h <;> simp_all

/-- Forward references, self calls, mutually recursive calls and lifted
closures resolve to the lexical definition even when handlers insert
more bodies into the same global table. -/
theorem global_correct (m : Module) (name : String) :
    (globalId m name).bind (globalBody m) = m.functions.find? (·.name == name) := by
  have h := global_resolution m name
  cases hi : globalId m name <;> rw [hi] at h
  · exact h.symm
  · obtain ⟨_,eq,found⟩ := h
    exact eq.trans found.symm

private def tuple (values : List String) :=
  if values.isEmpty then "()" else "(" ++ ", ".intercalate values ++ ",)"

private def rust (ty : Ty) := ty.rust .controlClosure

private abbrev Render := StateT (List Operation) HandlerExtension.Emit

private def slot (op : Operation) : Render Nat := do
  let ops ← get
  let i := ops.findIdx (·.key == op.key)
  if i == ops.length then set (ops ++ [op])
  return i

private def handlerTy (op : Operation) : String :=
  rust (.fnTy (op.params ++ [.contTy op.result op.result]) op.result)

/-- IDs follow first use. Rust emits the fields in key order. Declaring
an unused operation should introduce neither a slot nor a type reference. -/
private def frame (ops : List Operation) (deferred : Bool) : String :=
  let fields := ops.zipIdx.mergeSort fun a b => a.1.key ≤ b.1.key
  "\n#[derive(Default)]\nstruct HandlerFrame {\n    outer: Option<std::rc::Rc<HandlerFrame>>,\n" ++
    (if deferred then "    after: Option<Answers>,\n" else "") ++
    String.join (fields.map fun (op,i) => s!"    op{i}: Option<{handlerTy op}>,\n") ++ "}\n"

private def block (items : List String) : Render String :=
  liftM ((HandlerNestedSyntax.block items).run' [])

private def typeArgs (ts : List Ty) : String :=
  if ts.isEmpty then "" else "::<" ++ ", ".intercalate (ts.map rust) ++ ">"

private def typeParams (gs : List (String × Bool)) : String :=
  let vars := gs.zipIdx.map fun ((_,isCopy),i) =>
    s!"T{i}" ++ (if isCopy then ": Clone + 'static" else ": 'static")
  if vars.isEmpty then "" else "<" ++ ", ".intercalate vars ++ ">"

private def cloneOnRead : Ty → Bool
  | .fnTy .. | .param _ true => true
  | _ => false

private def Layout.bindLocal (l : Layout) (i : Nat) (ty : Ty) : Layout :=
  if cloneOnRead ty then {l with cloned := i :: l.cloned} else l

private def Layout.parameters (l : Layout) (params : List Ty) : Layout :=
  params.zipIdx.foldl (fun ctx (ty,i) => ctx.bindLocal i ty) l

private def Layout.readLocal (l : Layout) (i : Nat) : String :=
  s!"x{i}" ++ if l.cloned.contains i then ".clone()" else ""

private def Layout.capture (l : Layout) (caps : List (Nat × Ty)) : List String :=
  caps.map fun (i,_) => l.readLocal i

/- A loop jump is legal only when the caller returns that exact result.
The protected body of a handler has a return boundary of its own. -/
mutual
  private def selfTail (name : String) : Expr → Bool
    | .call f _ _ => f == name
    | .branch _ yes no => selfTail name yes || selfTail name no
    | .block xs => lastTail name xs
    | .letIn _ _ _ rest => selfTail name rest
    | _ => false
  private def lastTail (name : String) : List Expr → Bool
    | [] => false
    | [x] => selfTail name x
    | _ :: xs => lastTail name xs
end

private def scalar (kind : Op) (args : List String) : Render String := do
  let pureBlock (result : String) :=
    let bindings := args.zipIdx.map fun (x,i) => s!"let a{i} = {x}; "
    "{ " ++ String.join bindings ++ result ++ " }"
  match kind with
  | .add => return "add32(" ++ ", ".intercalate args ++ ")"
  | .isZero => return "is_zero(" ++ ", ".intercalate args ++ ")"
  | .format => return pureBlock "a0.to_string()"
  | .concat => return pureBlock "a0 + a1.as_str()"
  | .equal => return pureBlock "a0 == a1"
  | .tail => return pureBlock "a0.chars().skip(1).collect::<String>()"
  | _ => throw "expected scalar operation"

private def method : Op → Option String
  | .print => some "print"
  | .eprint => some "eprint"
  | .readLine => some "read-line"
  | .writeFile => some "write-file"
  | .readFile => some "read-file"
  | .signalPending => some "signal-pending"
  | _ => none

private def emitField (l : Layout) : Arm → Render String
  | .mk op site _ _ _ captures _ => do
    let some id := l.clauses.lookup site | throw "missing lifted clause"
    let index ← slot op
    let callback ← liftM (closure (handlerTy op) id (op.params.length + 1) (l.capture captures))
    return s!"op{index}: Some({callback}), "

mutual
  private def emitExpr (l : Layout) (tail : Option String) : Expr → Render String
    | .lit v => liftM (IOArtifact.renderLocal .controlClosure [] (.lit v))
    | .localVar index => pure (l.readLocal index)
    | .fnVal name ty actuals => do
      let some id := l.named.lookup name | throw s!"unknown function value {name}"
      let tmp ← liftM temp
      return "{ " ++ s!"let {tmp}: {rust ty} = std::rc::Rc::new(g{id}{typeArgs actuals}); {tmp}" ++ " }"
    | .lambda site caps params result _ => do
      let some id := l.named.lookup (lambdaName site) | throw "missing lifted lambda"
      liftM (closure (rust (.fnTy params result)) id params.length (l.capture caps))
    | .invoke _ target xs => do
      let callee ← emitExpr l none target
      let args ← emitArgs l false xs
      return s!"({callee})(" ++ ", ".intercalate (args ++ ["host"]) ++ ")?"
    | .branch test yes no => do
      return "if (" ++ (← emitExpr l none test) ++ ") { " ++ (← emitExpr l tail yes) ++
        " } else { " ++ (← emitExpr l tail no) ++ " }"
    | .block xs => do block (← emitBlock l tail xs)
    | .letIn i ty rhs (.block rest) => do
      let value ← emitExpr l none rhs
      let lines ← emitBlock (l.bindLocal i ty) tail rest
      let some last := lines.getLast? | throw "missing result after binding"
      let drops := lines.dropLast.map fun x => s!"std::mem::drop({x});\n    "
      return s!"let x{i}: {rust ty} = {value};\n    " ++ String.join drops ++ last
    | .letIn .. => throw "expected a block after binding"
    | .call name actuals xs => do
      let some id := l.named.lookup name | throw s!"unknown call target {name}"
      let args ← emitArgs l false xs
      if tail == some name then return "{ next = " ++ tuple args ++ "; continue 'recur }"
      return s!"g{id}{typeArgs actuals}(" ++ ", ".intercalate (args ++ ["host"]) ++ ")?"
    | .op kind site xs => do
      if let some host := method kind then
        -- Bind each operand immediately after evaluating it. In particular,
        -- the file path is bound before an effectful write-file argument.
        let (bindings,actuals) ← boundArgs l xs
        let args := actuals.map ("&" ++ ·)
        let call := s!"risp_io(host.io.{host.replace "-" "_"}({", ".intercalate args}), \"{host}\", {site})?"
        return if bindings.isEmpty then call else "{ " ++ bindings ++ call ++ " }"
      scalar kind (← emitArgs l (kind == .concat || kind == .equal || kind == .tail) xs)
    | .perform _ op xs => do
      let (bindings,args) ← boundArgs l xs
      let i ← slot op
      let params := ", ".intercalate (args ++ ["k","host"])
      return "{ " ++ bindings ++ s!"host.perform(\"{op.key}\", |frame| frame.op{i}.clone(), " ++
        s!"|handler, k, host| handler({params}))? " ++ "}"
    | .handle body arms _ => do
      let fields ← arms.mapM (emitField l)
      let inner ← emitExpr l none body
      return "{ let frame = HandlerFrame { " ++ String.join fields ++
        "..Default::default() }; host.handle(frame, |host| Ok(" ++ inner ++ "))? }"

  private def emitArgs (l : Layout) (inspect : Bool) : List Expr → Render (List String)
    | [] => pure []
    | x :: xs => do
      let rendered ← emitExpr l none x
      let arg := match x with
        | .localVar _ => rendered ++ if inspect then ".clone()" else ""
        | _ => rendered
      return arg :: (← emitArgs l inspect xs)

  private def boundArgs (l : Layout) : List Expr → Render (String × List String)
    | [] => pure ("",[])
    | x :: xs => do
      let value ← emitExpr l none x
      let name ← liftM temp
      let (next,args) ← boundArgs l xs
      return (s!"let {name} = {value}; " ++ next, name :: args)

  private def emitBlock (l : Layout) (tail : Option String) : List Expr → Render (List String)
    | [] => pure []
    | [x] => do return [← emitExpr l tail x]
    | x :: xs => do return (← emitExpr l none x) :: (← emitBlock l tail xs)
end

private def definition (l : Layout) (id : Nat) (f : Defn) : Render String := do
  let looped := f.generics.isEmpty && selfTail f.name f.body
  let l := l.parameters f.params
  let body ← emitExpr l (if looped then some f.name else none) f.body
  let types := f.params.map rust
  let params := types.zipIdx.map fun (ty,i) => s!"x{i}: {ty}, "
  let signature := s!"\nfn g{id}{typeParams f.generics}({String.join params}host: &mut ControlRun<'_>)"
  let wrapped := "Ok(" ++ body ++ ")"
  let result := if looped then
      let locals := tuple ((List.range types.length).map fun i => s!"x{i}")
      "let mut next = " ++ locals ++ ";\n    'recur: loop { let " ++ locals ++
        " = next; break 'recur " ++ wrapped ++ "; }"
    else wrapped
  return signature ++ s!" -> std::io::Result<{rust f.result}> " ++ "{\n    " ++ result ++ "\n}\n"

private def emitItem (l : Layout) (id : Nat) : Item → Render String
  | .named f => definition l id f
  | .clause _ op before reply post captures saved answer => do
    -- The lifted handler receives captures followed by the payload and
    -- token. Its deferred action can save any subset except the token.
    let ps := captures ++ op.params
    let scope := l.parameters ps
    let lines ← emitBlock scope none before
    -- Reserve the deferred result slot before emitting the reply. The
    -- reply may allocate its own temporaries or contain further handlers.
    let deferred ← post.mapM fun distance => do return (id + distance, ← liftM temp)
    let value ← emitExpr scope none reply
    let call := s!"(x{ps.length}).resume({value}, host)?"
    let body ← match deferred with
      | some (action,result) => do
        let fn ← liftM (closure (rust (.fnTy [answer] answer)) action 1 (scope.capture saved))
        let transfer := "{ " ++ s!"let {result} = {call}; let action = {fn}; " ++
          s!"host.defer(action)?; {result}" ++ " }"
        block (lines ++ [transfer])
      | none => if lines.isEmpty then pure call else block (lines ++ [call])
    let params := ps ++ [.contTy op.result op.result]
    return HandlerArtifact.function id (params.map rust) (rust op.result) body
  | .action after saved answer => do
    let i := saved.length
    let ty := rust answer
    let scope := l.parameters (saved ++ [answer])
    let lines ← emitBlock (scope.bindLocal (i+1) answer) none after
    let body ← if answer == .unit then block (s!"x{i}" :: lines) else do
      let some last := lines.getLast? | throw "missing deferred result"
      let drops := lines.dropLast.map fun x => s!"std::mem::drop({x});"
      let statements := [s!"let x{i+1}: {ty} = {scope.readLocal i};"] ++ drops ++ [last]
      pure ("{\n    " ++ "\n    ".intercalate statements ++ "\n}")
    return HandlerArtifact.function id (saved.map rust ++ [ty]) ty body

private def functions (l : Layout) : Render String := do
  let entries := l.items.mergeSort fun a b => a.1.1 ≤ b.1.1
  return String.join (← entries.mapM fun ((_,item),id) => emitItem l id item)

private def script (m : Module) (l : Layout) : Except String String := do
  let some f := m.defs.find? (·.name == "main") | throw "script requires main"
  let sig : IOFront.Definition := {
    name := f.name, params := f.params, result := f.result, generics := f.generics,
    decl := ⟨[],.lit .unit⟩, bodyOffset := 0, isPublic := true }
  IOArtifact.scriptWrapper [sig] .controlClosure (fun name => l.named.lookup name)
    "    let host = &mut ControlRun::new(host);\n"

def render (kind : HandlerArtifact.Artifact) (m : Module) : Except String String := do
  let l := layout m
  let ((fns,slots),_) ← ((functions l).run []).run 0
  let main ← match kind with
    | .module => pure ""
    | .script => script m l
  let runtime := if l.deferred then HandlerExtension.deepRuntime else HandlerArtifact.runtime
  return HandlerArtifact.support ++ runtime ++ fns ++ frame slots l.deferred ++ main

#print axioms global_correct
end Risp.HandlerGroup
