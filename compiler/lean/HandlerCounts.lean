import HandlerExtension

/-!
Checked fragment for one String → Unit operation, a U32 producer and a deep
handler whose suffix can log and transform the answer. The two passes over
the checked data below reconstruct the execution and the complete Rust file.
-/
namespace Risp.HandlerCounts
open IOReader (Tree)
open IOCompiler (Val)
open EffectHandlers (Label Row Closed residual)
open DeepHandlers (Code Clause Answer Admits)
open HandlerExtension

private structure Output where
  stderr : Bool
  site : Nat
  /-- None denotes the operation's owned String argument. -/
  text : Option String

private inductive Step where
  | request (text : String) (site : Nat)
  | output (out : Output)

private inductive Result where
  | same
  | fixed (n : UInt32)
  | add (n : UInt32) (left : Bool)

private structure Arm where
  resumeSite : Nat
  block : Bool
  bound : Bool
  pre : List Output
  post : List Output
  result : Result

private structure Display where
  name : String
  site : Nat
  stderr : Bool

private structure Module where
  key : String
  producer : String
  steps : List Step
  base : UInt32
  handler : String
  arm : Arm
  display : Option Display

private def ident := HandlerArtifact.validBinder

private def word : Tree → Except String UInt32
  | .atom s _ => do
    let some n := LastUse.Front.numeral s | throw "expected a decimal U32"
    unless n < 2^32 do throw "U32 out of range"
    return n.toUInt32
  | _ => throw "expected a U32 literal"

private def channel : String → Except String Bool
  | "print" => pure false
  | "eprint" => pure true
  | _ => throw "expected print or eprint"

private def output (label : Option String) : Tree → Except String Output
  | .group [.atom fn _, arg] site => do
    let err ← channel fn
    match arg with
    | .text s _ => return ⟨err,site,some s⟩
    | .atom name _ =>
      unless label == some name do throw "wrong output argument"
      return ⟨err,site,none⟩
    | _ => throw "expected a literal or the operation argument"
  | _ => throw "expected an output action"

private def readStep (key : String) : Tree → Except String Step
  | .group [.atom "perform" _, .atom name _, .text msg _] site => do
    unless name == key do throw "unknown operation"
    return .request msg site
  | t => return .output (← output none t)

private def resumeAt (k : String) : Tree → Except String Nat
  | .group [.atom "resume" _, .atom name _, .group [.atom "unit" _] _] site => do
    unless name == k do throw "wrong continuation"
    return site
  | _ => throw "expected a single resume with (unit)"

private def readResult (x : String) : Tree → Except String Result
  | .atom name pos => do
    if name == x then return .same
    return .fixed (← word (.atom name pos))
  | .group [.atom "add" _, .atom a i, .atom b j] _ => do
    if a == x then return .add (← word (.atom b j)) false
    unless b == x do throw "missing result of resume"
    return .add (← word (.atom a i)) true
  | _ => throw "expected the answer, a U32 or an addition"

private def direct (block : Bool) (pre : List Output) (k : String) :
    Tree → Except String Arm
  | .group [.atom "add" _, .group (.atom "resume" _ :: _) _, .group (.atom "resume" _ :: _) _] _ =>
    throw "expected a single resume, got two"
  | .group [.atom "add" _, .atom n pos, call] _ =>
    return ⟨← resumeAt k call, block, false, pre, [], .add (← word (.atom n pos)) true⟩
  | .group [.atom "add" _, call, n] _ =>
    return ⟨← resumeAt k call, block, false, pre, [], .add (← word n) false⟩
  | _ => throw "expected addition around resume"

private def readBlock (label k : String) (acc : List Output) : List Tree → Except String Arm
  | [] => throw "missing resume"
  | [call] => direct true acc.reverse k call
  | .group [.atom "let" _, .atom x _, call] _ :: rest => do
    unless ident x && x != k && x != label do throw "invalid result binder"
    let some ret := rest.getLast? | throw "missing handler result"
    let post ← rest.dropLast.mapM (output (some label))
    return ⟨← resumeAt k call, true, true, acc.reverse, post, ← readResult x ret⟩
  | action :: rest => do
    let out ← output (some label) action
    readBlock label k (out :: acc) rest

private def readArm (key : String) (t : Tree) : Except String Arm := do
  let .group [.atom op _, .group [.atom label _, .atom k _] _, body] _ := t
    | throw "expected (Effect.operation (label k) clause)"
  unless op == key && ident label && ident k && k != label do throw "invalid clause binders or operation"
  let arm ← match body with
    | .group (.atom "begin" _ :: ts) _ => readBlock label k [] ts
    | _ => direct false [] k body
  unless (arm.pre ++ arm.post).countP (·.text.isNone) ≤ 1 do throw "reused output label"
  return arm

private def readDisplay (handler : String) : List Tree → Except String (Option Display)
  | [] => pure none
  | [.group [.atom "def" _, .atom name _, .group [] _, .group [] _, .atom "Unit" _,
      .group [.atom fn _, .group [.atom "format-u32" _, .group [.atom f _] _] _] site] _] => do
    unless f == handler do throw "expected a call to the handler"
    return some ⟨name,site,← channel fn⟩
  | _ => throw "expected an optional Unit function printing the handled result"

private def readModule (forms : List Tree) : Except String Module := do
  let .group [.atom "effect" _, .atom family _,
      .group [.atom op _, .group [.atom "String" _] _, .atom "Unit" _] _] _ ::
    .group [.atom "def" _, .atom producer _, .group [] _, .group [] _, .atom "U32" _,
      .group (.atom "begin" _ :: ts) _] _ ::
    .group [.atom "def" _, .atom handler _, .group [] _, .group [] _, .atom "U32" _,
      .group [.atom "handle" _, .group [.atom f _] _, clause] _] _ :: rest := forms
    | throw "expected effect, U32 producer and U32 handler"
  let display ← readDisplay handler rest
  let names := [family,producer,handler] ++ display.toList.map Display.name
  unless LastUse.Front.identifier op && names.all ident && names.eraseDups.length == names.length && f == producer do
    throw "invalid definition or producer call"
  let key := family ++ "." ++ op
  let some last := ts.getLast? | throw "missing U32 answer"
  let steps ← ts.dropLast.mapM (readStep key)
  unless steps.any (fun s => match s with | .request .. => true | _ => false) do
    throw "expected at least one request"
  return ⟨key,producer,steps,← word last,handler,← readArm key clause,display⟩

/- Expose each request at its source offset. The producer returns a U32,
whereas the suspended operation itself resumes with Unit. -/
private def write (err : Bool) (text : String) : IOEffects.Request :=
  if err then .eprint text else .print text

private def Output.request (o : Output) (env : Val) :=
  write o.stderr (o.text.getD (match env with | .str s => s | _ => ""))

private def Output.label (o : Output) := Label.host (o.request .unit).effect

private theorem Output.same (o : Output) (env : Val) :
    Label.host (o.request env).effect = o.label := by
  cases h : o.stderr <;> simp [label, request, write, h, IOEffects.Request.effect]

private def Step.label (key : String) : Step → Label
  | .output o => o.label
  | .request .. => .operation key

private def work (key : String) (base : UInt32) : List Step → Code false
  | [] => .done (.word base)
  | .request text site :: rest =>
    .perform site key [.str text] (fun _ => work key base rest)
  | .output o :: rest => .ask (o.request .unit) (fun _ => work key base rest) o.site

private theorem work_admits (key : String) (base : UInt32) (steps : List Step) (r : Row)
    (ok : ∀ s ∈ steps, Step.label key s ∈ r) : Admits r (work key base steps) := by
  induction steps with
  | nil => trivial
  | cons s rest ih =>
    have first := ok s List.mem_cons_self
    have later := ih (fun a mem => ok a (List.mem_cons_of_mem _ mem))
    cases s <;> exact ⟨first,fun _ => later⟩

private def Result.apply (r : Result) (v : Val) : Val :=
  match r, v with
  | .add n true, .word m => .word (n + m)
  | .add n false, .word m => .word (m + n)
  | .fixed n, _ => .word n
  | _, x => x

private def outputs (env answer : Val) : List Output → Code false
  | [] => .done answer
  | o :: rest => .ask (o.request env) (fun _ => outputs env answer rest) o.site

private def withPre (arm : Arm) : List Output → Clause
  | [] => .resume arm.resumeSite (fun _ => .unit)
      (fun env x => outputs env (arm.result.apply x) arm.post)
  | o :: rest => .ask o.request (fun env _ => env) (withPre arm rest) o.site

private def payload : List Val → Val
  | [v] => v
  | _ => .unit

private def pre (a : Arm) (_ : String) (args : List Val) :=
  (withPre a a.pre).before (payload args)

private def post (a : Arm) (_ : String) (_ : List Val) := (withPre a a.pre).after

/-- The checked clause has a direct meaning even before splitting. Registration
of a deferred action preserves all prefix requests and the result transformer. -/
private theorem split_arm (a : Arm) (key : String) (args : List Val)
    (k : Val → DeepHandlers.Flow d n) :
    DeepHandlers.bind (DeepHandlers.execute n (pre a key args)) (fun r =>
      DeepHandlers.bind (k r.value) (fun x => DeepHandlers.execute d (post a key args r x.value))) =
      (withPre a a.pre).direct k (payload args) :=
  Clause.split_correct ..

private def Arm.row (a : Arm) : Row := (a.pre ++ a.post).map Output.label

private theorem arm_admits (a : Arm) (key : String) (args : List Val) :
    Admits a.row (pre a key args) ∧ ∀ r x, Admits a.row (post a key args r x) := by
  have before (env : Val) (xs : List Output) (sub : xs ⊆ a.pre) :
      Admits a.row ((withPre a xs).before env) := by
    induction xs with
    | nil => trivial
    | cons o rest ih =>
      refine ⟨?_,fun _ => ih (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
      rw [Output.same]
      exact List.mem_map_of_mem (List.mem_append_left _ (sub List.mem_cons_self))
  have after (r : Answer) (x : Val) (xs : List Output) :
      (withPre a xs).after r x = outputs r.saved (a.result.apply x) a.post := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  have written (env answer : Val) (xs : List Output) (sub : xs ⊆ a.post) :
      Admits a.row (outputs env answer xs) := by
    induction xs with
    | nil => trivial
    | cons o rest ih =>
      refine ⟨?_,fun _ => ih (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
      rw [Output.same]
      exact List.mem_map_of_mem (List.mem_append_right _ (sub List.mem_cons_self))
  refine ⟨before _ _ (fun _ h => h), fun r x => ?_⟩
  unfold post
  rw [after]
  exact written _ _ _ (fun _ h => h)

private def Module.inner (m : Module) := m.steps.map (Step.label m.key)
private def Module.row (m : Module) := residual (· == m.key) m.inner (fun _ => m.arm.row)

private theorem closed_outputs (os : List Output) : Closed (os.map Output.label) := by
  intro key mem
  obtain ⟨o,_,h⟩ := List.mem_map.mp mem
  contradiction

private theorem closed_module (m : Module) : Closed m.row := by
  intro key mem
  obtain ⟨l,h,got⟩ := List.mem_flatMap.mp mem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  cases s with
  | output o => simp [Step.label, Output.label] at got
  | request text site =>
    exact closed_outputs (m.arm.pre ++ m.arm.post) key (by simpa [Step.label, Arm.row] using got)

private def finish (showResult : Option Display) (v : Val) : Code false :=
  match showResult with
  | none => .done v
  | some f =>
    let text := match v with | .word n => toString n | _ => ""
    .ask (write f.stderr text) (fun _ => .done .unit) f.site

/-- Direct source evaluation calls the unsplit clause with the rest of the
producer. There is no stack of pending answer transformations here. -/
private def sourceWork (m : Module) : List Step → DeepHandlers.Flow 0 0
  | [] => .done {value := .word m.base}
  | .output o :: rest => .ask (o.request .unit) (fun _ => sourceWork m rest) o.site
  | .request text site :: rest =>
    .create site ((withPre m.arm m.arm.pre).direct (fun _ => sourceWork m rest) (.str text))

private def splitFrame (m : Module) : DeepHandlers.Frame 0 :=
  ⟨(· == m.key), fun key args n => DeepHandlers.execute n (pre m.arm key args),
    fun key args r x => DeepHandlers.execute 0 (post m.arm key args r x.value)⟩

private theorem steps_correspond (m : Module) (steps : List Step) :
    DeepHandlers.discharge (splitFrame m) (DeepHandlers.execute 0 (work m.key m.base steps)) =
      sourceWork m steps := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | output o =>
      simp [work, DeepHandlers.execute, DeepHandlers.discharge, sourceWork]
      exact funext fun _ => ih
    | request text site =>
      rw [work, DeepHandlers.execute, DeepHandlers.discharge,
        if_pos (show (splitFrame m).selects m.key = true by simp [splitFrame]), sourceWork]
      simp only [ih]
      exact congrArg (DeepHandlers.Flow.create site)
        (split_arm m.arm m.key [.str text] (fun _ => sourceWork m rest))

private def checkedEntry (m : Module) (display : Option Display) : Entry :=
  let out := display.toList.map (fun d => Label.host (write d.stderr "").effect)
  { name := (display.map Display.name).getD m.handler
    program := fun _ _ => .handle (· == m.key) (pre m.arm) (post m.arm)
      (work m.key m.base m.steps) (finish display)
    source := fun _ _ => DeepHandlers.bind (sourceWork m m.steps)
      (fun x => DeepHandlers.interpret 0 (finish display x.value))
    correspondence := by
      intro _ _
      change DeepHandlers.bind (DeepHandlers.route (splitFrame m)
        (DeepHandlers.execute 0 (work m.key m.base m.steps)) [])
        (fun x => DeepHandlers.execute 0 (finish display x.value)) = _
      rw [DeepHandlers.frame_correct, steps_correspond]
      simp only [DeepHandlers.lowering_correct]
      rfl
    row := m.row ++ out
    admits := by
      intro _ _
      refine ⟨m.inner,fun _ => m.arm.row, work_admits _ _ _ _ ?_,
        fun key args _ _ => arm_admits _ key args, List.subset_append_left _ _, ?_⟩
      · exact fun _ h => List.mem_map_of_mem h
      · intro x
        cases display with
        | none => trivial
        | some d =>
          refine ⟨List.mem_append_right _ ?_, fun _ => True.intro⟩
          cases h : d.stderr <;> simp [out, write, h, IOEffects.Request.effect]
    closed := by
      intro key mem
      rcases List.mem_append.mp mem with h | h
      · exact closed_module m key h
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp h
        contradiction }

/- Render lifted functions before ordinary functions. Source order determines
the function IDs, but lexical order determines the shared temporary counter. -/
private def literal (s : String) : Emit String := liftM (stringLit s)

private def host (err : Bool) (site : Nat) (arg : String) : Emit String := do
  let fn := if err then "eprint" else "print"
  hostCall fn fn site [arg]

private def printExpr (o : Output) : Emit String := do
  let arg ← match o.text with
    | some text => literal text
    | none => pure "x0"
  host o.stderr o.site arg

private def block (lines : List String) (result : String) : String :=
  "{\n    " ++ "\n    ".intercalate (lines ++ [result]) ++ "\n}"

private def drop (s : String) := "std::mem::drop(" ++ s ++ ");"

private def emitWork (m : Module) : Emit String := do
  let lines ← m.steps.mapM fun s => do
    match s with
    | .output o => return drop (← printExpr o)
    | .request text _ =>
      let t ← temp
      let req := "{ " ++ s!"let {t} = {← literal text}; host.perform(\"{m.key}\", " ++
        s!"|frame| frame.op0.clone(), |handler, k, host| handler({t}, k, host))? " ++ "}"
      return drop req
  return HandlerArtifact.function 0 [] "u32" (block lines s!"{m.base}u32")

private def Arm.labelCapture (a : Arm) := a.post.any (·.text.isNone)

/-- A literal to the left of a direct resume is evaluated first and
captured by value. With a named result it stays in the suffix. -/
private def Arm.leftCapture (a : Arm) : Option UInt32 :=
  match a.bound, a.result with
  | false, .add n true => some n
  | _, _ => none

private def Arm.preId (a : Arm) : Nat := if a.block then 2 else 3
private def Arm.postId (a : Arm) : Nat := if a.block then 3 else 2

private def emitPost (a : Arm) : Emit String := do
  let captures := if a.labelCapture then ["String"] else
    if a.leftCapture.isSome then ["u32"] else []
  let x := s!"x{captures.length}"
  let y := if a.bound then s!"x{captures.length+1}" else x
  let value := match a.result with
    | .same => y
    | .fixed n => s!"{n}u32"
    | .add n false => s!"add32({y}, {n}u32)"
    | .add n true => if a.bound then s!"add32({n}u32, {y})" else s!"add32(x0, {y})"
  let prints ← a.post.mapM fun o => do return drop (← printExpr o)
  let body := if a.bound then block (s!"let {y}: u32 = {x};" :: prints) value else value
  return HandlerArtifact.function a.postId (captures ++ ["u32"]) "u32" body

private def actionTy := "std::rc::Rc<dyn Fn(u32, &mut ControlRun<'_>) -> std::io::Result<u32>>"
private def callbackTy :=
  "std::rc::Rc<dyn Fn(String, Continuation<(), ()>, &mut ControlRun<'_>) -> std::io::Result<()>>"

private def emitPre (a : Arm) : Emit String := do
  let prints ← a.pre.mapM fun o => do return drop (← printExpr o)
  let t ← temp
  let cells := if a.labelCapture then ["x0"] else if a.leftCapture.isSome then ["x2"] else []
  let action ← closure actionTy a.postId 1 cells
  let defer := "{ " ++ s!"let {t} = (x1).resume((), host)?; let action = {action}; host.defer(action)?; {t}" ++ " }"
  let resume := match a.leftCapture with
    | none => defer
    | some n => block [s!"let x2: u32 = {n}u32;"] defer
  let body := if a.block then block prints resume else resume
  return HandlerArtifact.function a.preId ["String","Continuation<(), ()>"] "()" body

private def emitHandler (a : Arm) : Emit String := do
  let installed ← closure callbackTy a.preId 2 []
  let body := "{ let frame = HandlerFrame { op0: Some(" ++ installed ++
    "), ..Default::default() }; host.handle(frame, |host| Ok(g0(host)?))? }"
  return HandlerArtifact.function 1 [] "u32" body

private def emitDisplay (f : Display) : Emit String := do
  let body ← host f.stderr f.site "{ let a0 = g1(host)?; a0.to_string() }"
  return HandlerArtifact.function 4 [] "()" body

private def wrapper (m : Module) : Except String String := do
  if m.display.any (·.name == "main") then return ← scriptWrapper 4
  unless m.handler == "main" do throw "missing handled main"
  let signature : IOFront.Definition := {
    name := "main", params := [], result := .word
    decl := ⟨[],.lit (.word 0)⟩, bodyOffset := 0, isPublic := true }
  IOArtifact.scriptWrapper [signature] .controlClosure (fun _ => some 1)
    "    let host = &mut ControlRun::new(host);\n"

private def render (m : Module) (kind : HandlerArtifact.Artifact) : Except String String := do
  let fns := [(m.producer,emitWork m), (m.handler,emitHandler m.arm)] ++
    m.display.toList.map (fun d => (d.name,emitDisplay d))
  let sorted := (fns.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
  let (bodies,_) ← ([emitPost m.arm,emitPre m.arm] ++ sorted).mapM id |>.run 0
  let main ← match kind with
    | .module => pure ""
    | .script => wrapper m
  return HandlerArtifact.support ++ deepRuntime ++ String.join bodies ++ slotFrame callbackTy true ++ main

/-- Only the handled function and its optional display wrapper are closed
entries. The producer has an open row and cannot be run independently. -/
def prepare (forms : List Tree) : Except String CheckedModule := do
  let m ← readModule forms
  let entries := checkedEntry m none :: m.display.toList.map (fun f => checkedEntry m (some f))
  return ⟨entries, render m⟩

#print axioms steps_correspond
#print axioms arm_admits
#print axioms closed_module

end Risp.HandlerCounts
