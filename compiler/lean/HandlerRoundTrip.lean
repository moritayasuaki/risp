import HandlerExtension

/-! A request carries a String → Unit callback. The clause returns a closure
that saves the payload, then registers an output action on the Unit answer.
The body invokes the returned closure with a literal or a fresh input line.
A single owned path can be captured by either the payload or the suffix. -/
namespace Risp.HandlerRoundTrip
open HandlerExtension
open IOCompiler (Val)
open IOEffects (Request Effect)
open IOReader (Tree)
open DeepHandlers (Code Flow Admits)
open EffectHandlers (Row Closed residual)

inductive Input where
  | line (site : Nat)
  | literal (text : String)

inductive Sink where
  | stdout | stderr | file
  deriving DecidableEq

structure Output where
  sink : Sink
  site : Nat

def Output.captures (o : Output) : Bool := o.sink == .file

structure Plan where
  name : String
  key : String
  performSite : Nat
  resumeSite : Nat
  input : Input
  send : Output
  before : String
  after : Output
  notice : String

def Plan.hasPath (p : Plan) : Bool := p.send.captures || p.after.captures

private def binder := HandlerArtifact.validBinder

private def readInput : Tree → Except String Input
  | .group [.atom "read-line" _] site => pure (.line site)
  | .text s _ => pure (.literal s)
  | _ => throw "expected a literal or (read-line) as callback input"

private def readOutput (path : Option String) : Tree → Except String (Output × Tree)
  | .group [.atom "print" _, text] site => pure (⟨.stdout,site⟩,text)
  | .group [.atom "eprint" _, text] site => pure (⟨.stderr,site⟩,text)
  | .group [.atom "write-file" _, .atom dest _, text] site =>
    if path == some dest then pure (⟨.file,site⟩,text) else throw "expected the captured path"
  | _ => throw "expected print, eprint or write-file"

private def readLambda (t : Tree) : Except String (String × Tree) := do
  let .group [.atom "lambda" _, .group [.group [.atom arg _, .atom "String" _] _] _,
      .atom "Unit" _, body] _ := t | throw "expected a String → Unit callback"
  unless binder arg do throw "invalid callback binder"
  return (arg,body)

private def readPlan (forms : List Tree) : Except String Plan := do
  let [declaration, definition] := forms | throw "expected an effect and a single entry"
  let (family,key) ← callbackOperation declaration
  let .group [.atom "def" _, .atom name _, .group [] _, .group params _, .atom "Unit" _,
      .group [.atom "handle" _, body, clause] _] _ := definition
    | throw "expected a handler returning Unit"
  unless binder name && family != name do throw "invalid entry name"
  let path ← match params with
    | [] => pure none
    | [.group [.atom param _, .atom "String" _] _] =>
      if binder param then pure (some param) else throw "invalid path binder"
    | _ => throw "expected zero arguments or an owned String path"
  let .group [.atom "invoke" _, .group [.atom "perform" _, .atom request _, arg] performSite,
      input] _ := body | throw "expected an immediate call of the operation reply"
  let (message, emit) ← readLambda arg
  let (send, .atom forwarded _) ← readOutput path emit | throw "expected the callback argument"
  unless request == key && path != some message && forwarded == message do
    throw "invalid operation or payload"
  let .group [.atom handled _, .group [.atom callback _, .atom k _] _,
      .group [.atom "begin" _, .group [.atom "resume" _, .atom token _, reply] resumeSite,
        suffix] _] _ := clause | throw "expected a resume and an output action"
  unless handled == key && binder callback && binder k && callback != k && token == k &&
      path != some callback && path != some k do throw "invalid clause or token"
  let (text, invoke) ← readLambda reply
  let .group [.atom "invoke" _, .atom callee _,
      .group [.atom "string-concat" _, .text before _, .atom word _] _] _ := invoke
    | throw "expected a call of the saved callback with a literal prefix"
  unless text != callback && text != k && callee == callback && word == text do
    throw "invalid callback capture or argument"
  let (after, .text notice _) ← readOutput path suffix | throw "expected a literal after resume"
  unless !(send.captures && after.captures) && path.isSome == (send.captures || after.captures) do
    throw "the path must be captured exactly once"
  return ⟨name,key,performSite,resumeSite,← readInput input,send,before,after,notice⟩

def Output.request (out : Output) (path text : String) : Request :=
  match out.sink with
  | .stdout => .print text
  | .stderr => .eprint text
  | .file => .writeFile path text

def Output.effect (out : Output) := (out.request "" "").effect

private theorem output_effect (out : Output) (path text : String) :
    (out.request path text).effect = out.effect := by
  cases out with | mk sink site => cases sink <;> rfl

def Output.run (out : Output) (path text : String) : Code false :=
  .ask (out.request path text) (fun _ => .done .unit) out.site

def Plan.payload (p : Plan) (path : String) : Val :=
  if p.send.captures then .closed (.fnVal "#lambda0") (.str path) else .fnVal "#lambda0"

def decorate (callback : Val) : Val := .closed (.fnVal "#lambda1") callback

/-- The returned closure must contain the earlier lambda. Recover the file
name from that saved lambda, never from the currently installed handler. -/
private def unpack : Val → Option String
  | .closed (.fnVal "#lambda1") (.closed (.fnVal "#lambda0") (.str path)) => some path
  | .closed (.fnVal "#lambda1") (.fnVal "#lambda0") => some ""
  | _ => none

def Plan.invoke (p : Plan) (reply : Val) (text : String) : Code false :=
  match unpack reply with
  | some path => p.send.run path (p.before ++ text)
  | none => .failed "invalid decorated callback"

def Plan.call (p : Plan) (reply : Val) : Code false :=
  match p.input with
  | .line site => .ask .readLine (p.invoke reply) site
  | .literal text => p.invoke reply text

def Plan.program (p : Plan) (path : String) : Code false :=
  .handle (· == p.key)
    (fun _ args => .resume p.resumeSite (decorate (args.headD .unit))
      (if p.after.captures then .str path else .unit))
    (fun _ _ r _ => p.after.run (match r.saved with | .str dest => dest | _ => "") p.notice)
    (.perform p.performSite p.key [p.payload path] p.call) .done

def Plan.inner (p : Plan) : Row :=
  .operation p.key :: .host p.send.effect ::
    match p.input with | .line _ => [.host .readLine] | .literal _ => []

def Plan.row (p : Plan) : Row :=
  residual (· == p.key) p.inner (fun _ => [.host p.after.effect])

private theorem invoke_admits (p : Plan) (reply : Val) (text : String) :
    Admits p.inner (p.invoke reply text) := by
  unfold Plan.invoke
  cases unpack reply with
  | none => trivial
  | some path => exact ⟨by simp [output_effect,Plan.inner], fun _ => trivial⟩

theorem Plan.admits (p : Plan) (path : String) : Admits p.row (p.program path) := by
  refine ⟨p.inner,fun _ => [.host p.after.effect],?_,?_,List.Subset.refl _,fun _ => trivial⟩
  · refine ⟨List.mem_cons_self,fun reply => ?_⟩
    unfold Plan.call
    cases h : p.input with
    | literal text => exact invoke_admits p reply text
    | line site => exact ⟨by simp [Plan.inner,h,Request.effect], invoke_admits p reply⟩
  · intro key args _ _
    exact ⟨trivial,fun _ _ => ⟨by simp [output_effect], fun _ => trivial⟩⟩

theorem Plan.closed (p : Plan) : Closed p.row := by
  intro key
  cases h : p.input <;> simp [Plan.row,Plan.inner,residual,h]

/-- The request and reply are pure closure construction. This normal form
also determines the exact path, decorated message, post-resume logging order,
and which requests are skipped if a preceding host operation fails. -/
def Plan.trace (p : Plan) (path : String) : Flow 0 0 :=
  let send := fun text => Flow.ask (p.send.request path (p.before ++ text))
    (fun _ => .ask (p.after.request path p.notice) (fun _ => .done {value := .unit}) p.after.site)
    p.send.site
  .create p.performSite (.transfer p.resumeSite (decorate (p.payload path))
    (match p.input with
     | .line site => .ask .readLine send site
     | .literal text => send text))

theorem Plan.exact_trace (p : Plan) (path : String) :
    DeepHandlers.execute 0 (p.program path) = p.trace path := by
  rw [DeepHandlers.lowering_correct]
  cases p with
  | mk name key ps rs input send before after notice =>
    cases send with
    | mk sink site =>
      cases after with
      | mk dest atByte =>
        cases sink <;> cases dest <;> cases input <;>
          simp [Plan.program,Plan.payload,Plan.trace,Plan.call,Plan.invoke,
            decorate,unpack,Output.run,Output.request,Output.captures,
            DeepHandlers.interpret,DeepHandlers.discharge,DeepHandlers.bind] <;> rfl

/- Lifted definitions are emitted in label order. Their function IDs instead
follow the source traversal of the checked entry and its nested callbacks. -/
open IOFront (Ty)
open HandlerArtifact (function Artifact)

private def callback : Ty := .fnTy [.str] .unit
private def token : Ty := .contTy callback callback
private def handler : Ty := .fnTy [callback,token] callback
private def action : Ty := .fnTy [.unit] .unit
private def rust (ty : Ty) := ty.rust .controlClosure

private def capturePath (o : Output) : Option String := if o.captures then some "x0" else none
private def pathArg (o : Output) : List String := if o.captures then ["String"] else []

private def output (o : Output) (value : String) : Emit String := do
  let (op,method) := match o.sink with
    | .stdout => ("print","print")
    | .stderr => ("eprint","eprint")
    | .file => ("write-file","write_file")
  hostCall op method o.site ((capturePath o).toList ++ [value])

private def bodies (p : Plan) : Emit String := do
  let sink := function 1 (pathArg p.send ++ ["String"]) "()"
    (← output p.send (if p.send.captures then "x1" else "x0"))
  let pref ← liftM (stringLit p.before)
  let decorator := function 4 [rust callback,"String"] "()"
    ("(x0.clone())({ let a0 = " ++ pref ++ "; let a1 = x1.clone(); a0 + a1.as_str() }, host)?")
  let log ← output p.after (← liftM (stringLit p.notice))
  let i := (pathArg p.after).length
  let post := function 3 (pathArg p.after ++ ["()"]) "()"
    ("{\n    " ++ s!"std::mem::drop(x{i});\n    " ++ log ++ "\n}")
  let result ← temp
  let reply ← closure (rust callback) 4 1 [s!"x{i}.clone()"]
  let suffix ← closure (rust action) 3 1 (capturePath p.after).toList
  let clause := function 2 (pathArg p.after ++ [rust callback,rust token]) (rust callback)
    ("{\n    { " ++ s!"let {result} = (x{i+1}).resume({reply}, host)?; " ++
      s!"let action = {suffix}; host.defer(action)?; {result}" ++ " }\n}")
  let installed ← closure (rust handler) 2 2 (capturePath p.after).toList
  let payload ← closure (rust callback) 1 1 (capturePath p.send).toList
  let tmp ← temp
  let request := "{ " ++ s!"let {tmp} = {payload}; host.perform(\"{p.key}\", " ++
    s!"|frame| frame.op0.clone(), |handler, k, host| handler({tmp}, k, host))?" ++ " }"
  let input ← match p.input with
    | .literal text => liftM (stringLit text)
    | .line site => pure s!"risp_io(host.io.read_line(), \"read-line\", {site})?"
  let entry := function 0 (if p.hasPath then ["String"] else []) "()"
    ("{ let frame = HandlerFrame { op0: Some(" ++ installed ++
      "), ..Default::default() }; host.handle(frame, |host| Ok((" ++ request ++
      ")(" ++ input ++ ", host)?))? }")
  return sink ++ decorator ++ post ++ clause ++ entry

def Plan.render (p : Plan) (kind : Artifact) : Except String String := do
  let (functions,_) ← (bodies p).run 0
  let script ← match kind with
    | .module => pure ""
    | .script => do
      unless p.name == "main" do throw "script requires main"
      scriptWrapper 0 p.hasPath
  return HandlerArtifact.support ++ deepRuntime ++ functions ++ slotFrame (rust handler) true ++ script

def prepare (forms : List Tree) : Except String CheckedModule := do
  let p ← readPlan forms
  let entry : Entry := {
    name := p.name
    takesArgument := p.hasPath
    program := fun path _ => p.program path
    source := fun path _ => p.trace path
    correspondence := fun path _ => p.exact_trace path
    row := p.row
    admits := fun path _ => p.admits path
    closed := p.closed }
  return ⟨[entry],p.render⟩

#print axioms Plan.admits
#print axioms Plan.closed
#print axioms Plan.exact_trace
end Risp.HandlerRoundTrip
