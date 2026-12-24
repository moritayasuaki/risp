import HandlerExtension

/-! One operation takes and returns a String → Unit callback. The checked
factory handles its own perform, possibly logging while creating the returned
function. Invocation may use a captured string and/or the supplied callback.
A caller may obtain either string from stdin, including after creation.
-/
namespace Risp.HandlerCallbacks
open IOReader (Tree)
open IOCompiler (Val)
open EffectHandlers (Row Label residual Closed)
open DeepHandlers (Code Admits)
open HandlerExtension

inductive Sink where
  | quiet
  | print (site : Nat)
  | eprint (site : Nat)
  | write (site : Nat) (path : String)

inductive Input where
  | literal (s : String)
  | read (site : Nat)

inductive Transform where
  | plain
  | before (fixed : Option String)
  | after (fixed : Option String)

inductive Reply where
  | pass
  | forward (t : Transform)
  | writer (site : Nat)
  | localSink (sink : Sink)

structure Factory where
  key : String
  output : String
  sink : Sink
  name : String
  performSite : Nat
  resumeSite : Nat
  before : List (Sink × String)
  reply : Reply

structure Caller where
  name : String
  capture : Input
  message : Input

private def ident := HandlerArtifact.validBinder

private def readSink (arg : String) : Tree → Except String Sink
  | .group [.atom "unit" _] _ => pure .quiet
  | .group [.atom "print" _, .atom x _] site =>
    if x == arg then pure (.print site) else throw "expected callback argument"
  | .group [.atom "eprint" _, .atom x _] site =>
    if x == arg then pure (.eprint site) else throw "expected callback argument"
  | .group [.atom "write-file" _, .text path _, .atom x _] site =>
    if x == arg then pure (.write site path) else throw "expected callback argument"
  | _ => throw "unsupported callback sink"

private def readOutput (form : Tree) : Except String (String × Sink) := do
  let .group [.atom "def" _, .atom name _, .group [] _,
      .group [.group [.atom x _, .atom "String" _] _] _, .atom "Unit" _, body] _ := form
    | throw "expected a String → Unit output function"
  unless ident name && ident x do throw "invalid output function or parameter"
  return (name, ← readSink x body)

private def readTransform (capture x : String) (arg : Tree) : Except String Transform := do
  let side : Tree → Except String (Option String)
    | .atom s _ => if s == capture then pure none else throw "expected captured string"
    | .text s _ => pure (some s)
    | _ => throw "expected literal or captured string"
  match arg with
  | .atom s _ => if s == x then return .plain else throw "wrong callback parameter"
  | .group [.atom "string-concat" _, lhs, rhs] _ =>
    if let .atom s _ := rhs then
      if s == x then return .before (← side lhs)
    if let .atom s _ := lhs then
      if s == x then return .after (← side rhs)
    throw "expected a prefix or suffix on the parameter"
  | _ => throw "unsupported callback transform"

private def readReply (p f k : String) (arg : Tree) : Except String Reply := do
  if let .atom s _ := arg then
    unless s == f do throw "expected the callback payload"
    return .pass
  let .group [.atom "lambda" _, .group [.group [.atom x _, .atom "String" _] _] _,
    .atom "Unit" _, body] _ := arg | throw "expected a String → Unit callback"
  unless ident x && ![p,f,k].contains x do throw "invalid or shadowed callback binder"
  match body with
  | .group [.atom "invoke" _, .atom target _, value] _ =>
    unless target == f do throw "expected invocation of the operation payload"
    return .forward (← readTransform p x value)
  | .group [.atom "write-file" _, .atom path _, .atom msg _] site =>
    unless path == p && msg == x do throw "expected captured path and callback text"
    return .writer site
  | _ => return .localSink (← readSink x body)

private def readBefore : Tree → Except String (Sink × String)
  | .group [.atom "print" _, .text msg _] site => pure (.print site,msg)
  | .group [.atom "eprint" _, .text msg _] site => pure (.eprint site,msg)
  | .group [.atom "write-file" _, .text path _, .text msg _] site => pure (.write site path,msg)
  | _ => throw "expected a literal output effect before resume"

private def readFactory (key output : String) (sink : Sink) (form : Tree) : Except String Factory := do
  let .group [.atom "def" _, .atom name _, .group [] _,
    .group [.group [.atom p _, .atom "String" _] _] _, result, body] _ := form
    | throw "expected a factory taking a String"
  unless ident name && ident p && callbackType result do throw "invalid factory interface"
  let .group [.atom "handle" _,
    .group [.atom "perform" _, .atom op _, .group [.atom "fn-val" _, .atom payload _] _] performSite,
    .group [.atom handled _, .group [.atom f _, .atom k _] _, clause] _] _ := body
    | throw "expected a handled request with a function payload"
  unless op == key && handled == key && payload == output do throw "wrong operation or payload"
  unless ident f && ident k && p != f && p != k && f != k do throw "invalid or shadowed handler binder"
  let (before,tail) ← match clause with
    | .group (.atom "begin" _ :: stmts) _ => do
      let last :: rest := stmts.reverse | throw "empty clause"
      unless !rest.isEmpty do throw "empty prelude"
      pure (← rest.reverse.mapM readBefore, last)
    | _ => pure ([],clause)
  let .group [.atom "resume" _, .atom target _, reply] resumeSite := tail
    | throw "expected a tail resume"
  unless target == k do throw "wrong continuation"
  return ⟨key,output,sink,name,performSite,resumeSite,before,← readReply p f k reply⟩

private def readInput : Tree → Except String Input
  | .text s _ => pure (.literal s)
  | .group [.atom "read-line" _] site => pure (.read site)
  | _ => throw "expected a literal or read-line"

private def readCaller (factory : String) (form : Tree) : Except String Caller := do
  let .group [.atom "def" _, .atom name _, .group [] _, .group [] _, .atom "Unit" _,
    .group [.atom "invoke" _, .group [.atom f _, capture] _, msg] _] _ := form
    | throw "expected invocation of the returned callback"
  unless ident name && f == factory do throw "wrong callback factory"
  return ⟨name, ← readInput capture, ← readInput msg⟩


/- Effects and semantics. The explicit closure layout follows the order of
the original binders, first the captured string and then the callback. -/
abbrev Effects := List IOEffects.Effect
def hosts (ops : Effects) : Row := ops.map Label.host

private theorem closed_hosts (ops : Effects) : Closed (hosts ops) := by
  simp [Closed,hosts]

def Sink.effects : Sink → Effects
  | .quiet => []
  | .print _ => [.print]
  | .eprint _ => [.eprint]
  | .write .. => [.writeFile]

def Sink.run (out : Sink) (msg : String) (next : Code b) : Code b :=
  match out with
  | .quiet => next
  | .print i => .ask (.print msg) (fun _ => next) i
  | .eprint i => .ask (.eprint msg) (fun _ => next) i
  | .write i path => .ask (.writeFile path msg) (fun _ => next) i

private theorem Sink.admits (out : Sink) (msg : String) {next : Code b} {row : Effects}
    (ok : Admits (hosts row) next) (sub : out.effects ⊆ row) :
    Admits (hosts row) (out.run msg next) := by
  cases out with
  | quiet => exact ok
  | print | eprint | write => exact ⟨List.mem_map_of_mem (sub List.mem_cons_self), fun _ => ok⟩

def Input.effects : Input → Effects
  | .literal _ => []
  | .read _ => [.readLine]

def Input.run (input : Input) (next : String → Code false) : Code false :=
  match input with
  | .literal s => next s
  | .read site => .ask .readLine next site

private theorem Input.admits (input : Input) (next : String → Code false) {row : Effects}
    (sub : input.effects ⊆ row) (ok : ∀ x, Admits (hosts row) (next x)) :
    Admits (hosts row) (input.run next) := by
  cases input with
  | literal s => exact ok s
  | read i => exact ⟨List.mem_map_of_mem (sub List.mem_cons_self),ok⟩

def Transform.eval (t : Transform) (capture msg : String) : String :=
  match t with
  | .plain => msg
  | .before s => s.getD capture ++ msg
  | .after s => msg ++ s.getD capture

def Reply.capturesString : Reply → Bool
  | .forward (.before none) | .forward (.after none) | .writer _ => true
  | _ => false

def Reply.capturesFunction : Reply → Bool
  | .forward _ => true
  | _ => false

def Reply.hasLambda : Reply → Bool
  | .pass => false
  | _ => true

def Reply.effects (r : Reply) (out : Sink) : Effects :=
  match r with
  | .pass | .forward _ => out.effects
  | .writer _ => [.writeFile]
  | .localSink sink => sink.effects

/-- Direct evaluation in the lexical environment of the returned function. -/
def Reply.direct (r : Reply) (out : Sink) (capture msg : String) : Code false :=
  let done := Code.done .unit
  match r with
  | .pass => out.run msg done
  | .forward t => out.run (t.eval capture msg) done
  | .writer i => .ask (.writeFile capture msg) (fun _ => done) i
  | .localSink sink => sink.run msg done

/-- The inner lambda is lifted before its enclosing clause. -/
def Reply.pack (r : Reply) (capture : String) (callback : Val) : Val :=
  if !r.hasLambda then callback else
    let fn := Val.fnVal "#lambda1"
    let fn := if r.capturesString then Val.closed fn (.str capture) else fn
    if r.capturesFunction then .closed fn callback else fn

/-- Match the lifted function and its explicit environment. A malformed
closure cannot introduce requests outside the row of the callback. -/
private def unpack (r : Reply) (name : String) (v : Val) : Option String := do
  if !r.hasLambda then
    guard (v = .fnVal name)
    return ""
  let fn ← if r.capturesFunction then do
      let .closed f cb := v | none
      guard (cb = .fnVal name)
      pure f
    else pure v
  if r.capturesString then
    let .closed f (.str p) := fn | none
    guard (f = .fnVal "#lambda1")
    return p
  guard (fn = .fnVal "#lambda1")
  return ""

def Reply.dispatch (r : Reply) (out : Sink) (name : String) (v : Val) (msg : String) : Code false :=
  match unpack r name v with
  | some p => r.direct out p msg
  | none => .failed "malformed callback environment"

/-- The code using explicit captures computes exactly the lexical callback
for every supplied text, output action and captured prefix, suffix or path. -/
theorem closure_conversion (r : Reply) (out : Sink) (name capture msg : String) :
    r.dispatch out name (r.pack capture (.fnVal name)) msg = r.direct out capture msg := by
  cases r <;> simp [Reply.dispatch,unpack,Reply.pack,Reply.capturesFunction,
    Reply.hasLambda,Reply.capturesString,guard,Reply.direct,Transform.eval]
  rename_i t
  cases t <;> simp
  all_goals rename_i fixed
  all_goals cases fixed <;> rfl

private theorem Reply.admits (r : Reply) (out : Sink) (capture msg : String) {row : Effects}
    (sub : r.effects out ⊆ row) : Admits (hosts row) (r.direct out capture msg) := by
  cases r with
  | pass | forward => exact out.admits _ True.intro sub
  | localSink sink => exact sink.admits _ True.intro sub
  | writer i => exact ⟨List.mem_map_of_mem (sub List.mem_cons_self),fun _ => True.intro⟩

private theorem Reply.dispatch_admits (r : Reply) (out : Sink) (name : String) (v : Val)
    (msg : String) {row : Effects} (sub : r.effects out ⊆ row) :
    Admits (hosts row) (r.dispatch out name v msg) := by
  unfold dispatch
  cases unpack r name v with
  | none => exact True.intro
  | some p => exact r.admits out p msg sub

def beforeEffects (actions : List (Sink × String)) : Effects :=
  actions.flatMap fun (out,_) => out.effects

private def beforeResume (actions : List (Sink × String)) (tail : Code true) : Code true :=
  actions.foldr (fun (out,msg) rest => out.run msg rest) tail

private theorem before_admits (actions : List (Sink × String)) (i : Nat) (v : Val)
    {row : Effects} (sub : beforeEffects actions ⊆ row) :
    Admits (hosts row) (beforeResume actions (.resume i v)) := by
  induction actions with
  | nil => exact True.intro
  | cons pair rest ih =>
    rcases pair with ⟨out,msg⟩
    apply out.admits msg
    · exact ih fun _ h => sub (List.mem_append_right _ h)
    · exact fun _ h => sub (List.mem_append_left _ h)

def Factory.create (f : Factory) (p : String) (next : Val → Code false) : Code false :=
  .handle (· == f.key)
    (fun _ args =>
      let cb := match args with | [v] => v | _ => .unit
      beforeResume f.before (.resume f.resumeSite (f.reply.pack p cb)))
    (fun _ _ _ answer => .done answer)
    (.perform f.performSite f.key [.fnVal f.output] .done) next

private theorem Factory.create_admits (f : Factory) (p : String) (next : Val → Code false)
    {row : Effects} (sub : beforeEffects f.before ⊆ row)
    (ok : ∀ v, Admits (hosts row) (next v)) :
    Admits (hosts row) (f.create p next) := by
  refine ⟨[.operation f.key], fun _ => hosts row, ⟨List.mem_cons_self,fun _ => True.intro⟩,
    fun _ _ _ _ => ⟨before_admits _ _ _ sub,fun _ _ => True.intro⟩, ?_, ok⟩
  simp [residual]

def Caller.effects (c : Caller) (f : Factory) : Effects :=
  c.capture.effects ++ beforeEffects f.before ++ c.message.effects ++ f.reply.effects f.sink

def Caller.program (c : Caller) (f : Factory) : Code false :=
  c.capture.run fun p => f.create p fun cb =>
    c.message.run fun msg => f.reply.dispatch f.sink f.output cb msg

theorem Caller.admits (c : Caller) (f : Factory) : Admits (hosts (c.effects f)) (c.program f) := by
  apply c.capture.admits
  · simp [effects]
  intro p
  apply f.create_admits
  · simp [effects]
  intro cb
  apply c.message.admits
  · exact fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  intro msg
  apply Reply.dispatch_admits
  exact fun _ h => List.mem_append_right _ h


open DeepHandlers (Flow Answer execute interpret lowering_correct)

/-- Canonical representation for the reply in the observable transfer.
The source consumer uses the lexical callback directly, without projecting
or applying this representation. -/
def Reply.value (r : Reply) (name capture : String) : Val :=
  match r with
  | .pass => .fnVal name
  | .localSink _ => .fnVal "#lambda1"
  | .writer _ => .closed (.fnVal "#lambda1") (.str capture)
  | .forward (.before none) | .forward (.after none) =>
    .closed (.closed (.fnVal "#lambda1") (.str capture)) (.fnVal name)
  | .forward _ => .closed (.fnVal "#lambda1") (.fnVal name)

theorem closure_layout (r : Reply) (name capture : String) :
    r.pack capture (.fnVal name) = r.value name capture := by
  cases r with
  | pass | localSink | writer => rfl
  | forward t =>
    cases t with
    | plain => rfl
    | before s | after s => cases s <;> rfl

private def beforeFlow (actions : List (Sink × String)) (tail : Flow 0 1) : Flow 0 1 :=
  match actions with
  | [] => tail
  | (out,msg) :: rest =>
    let next := beforeFlow rest tail
    match out with
    | .quiet => next
    | .print site => .ask (.print msg) (fun _ => next) site
    | .eprint site => .ask (.eprint msg) (fun _ => next) site
    | .write site path => .ask (.writeFile path msg) (fun _ => next) site

private theorem before_correct (actions : List (Sink × String)) (i : Nat) (v : Val)
    (next : Answer → Flow 0 0) :
    DeepHandlers.bind (interpret 0 (beforeResume actions (.resume i v))) next =
      beforeFlow actions (.transfer i v (next ⟨v,.unit⟩)) := by
  induction actions with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨out,msg⟩
    cases out <;> simp [beforeResume,Sink.run,interpret,DeepHandlers.bind,beforeFlow] at ih ⊢
    · exact ih
    all_goals exact funext (fun _ => ih)

def Factory.source (f : Factory) (p : String) (next : Flow 0 0) : Flow 0 0 :=
  .create f.performSite (beforeFlow f.before
    (.transfer f.resumeSite (f.reply.value f.output p) next))

theorem creation_correct (f : Factory) (p : String) (next : Val → Code false) :
    interpret 0 (f.create p next) =
    f.source p (interpret 0 (next (f.reply.pack p (.fnVal f.output)))) := by
  simp [Factory.create,interpret,DeepHandlers.discharge,DeepHandlers.bind,
    DeepHandlers.bind_bind,Factory.source,closure_layout]
  exact before_correct f.before f.resumeSite (f.reply.value f.output p)
    (fun x => interpret 0 (next x.value))

def Input.source (i : Input) (k : String → Flow 0 0) : Flow 0 0 :=
  match i with
  | .literal x => k x
  | .read site => .ask .readLine k site

private theorem input_correct (i : Input) (next : String → Code false) :
    interpret 0 (i.run next) = i.source (fun x => interpret 0 (next x)) := by
  cases i <;> rfl

def Caller.source (c : Caller) (f : Factory) : Flow 0 0 :=
  c.capture.source fun p => f.source p <|
    c.message.source fun msg => interpret 0 (f.reply.direct f.sink p msg)

theorem Caller.correspondence (c : Caller) (f : Factory) :
    execute 0 (c.program f) = c.source f := by
  simp only [lowering_correct,program,input_correct,creation_correct,closure_conversion,source]

/- The compiler numbers globals by body position, then prints them in
symbol order. The returned lambda is lifted before the handler clause,
although its body occurs inside that clause in the source. -/
private def lit (s : String) : Emit String := liftM (stringLit s)

private def callbackTy := "std::rc::Rc<dyn Fn(String, &mut ControlRun<'_>) -> std::io::Result<()>>"
private def contTy := s!"Continuation<{callbackTy}, {callbackTy}>"
private def handlerTy := s!"std::rc::Rc<dyn Fn({callbackTy}, {contTy}, &mut ControlRun<'_>) -> std::io::Result<{callbackTy}>>"

private def sinkExpr (sink : Sink) (text : String) : Emit String := do
  match sink with
  | .quiet => return "()"
  | .print site => hostCall "print" "print" site [text]
  | .eprint site => hostCall "eprint" "eprint" site [text]
  | .write site path => hostCall "write-file" "write_file" site [← lit path,text]

private def inputExpr : Input → Emit String
  | .literal s => lit s
  | .read site => hostCall "read-line" "read_line" site []

private def transformExpr (t : Transform) (text : String) : Emit String := do
  let piece := fun (s : Option String) => match s with
    | none => pure "x0.clone()"
    | some value => lit value
  let concat := fun (a b : String) => "{ let a0 = " ++ a ++ "; let a1 = " ++ b ++ "; a0 + a1.as_str() }"
  match t with
  | .plain => return text
  | .before s => return concat (← piece s) (text ++ ".clone()")
  | .after s => return concat (text ++ ".clone()") (← piece s)

private def capturedString (r : Reply) : List String := if r.capturesString then ["String"] else []

private def callbackDef (r : Reply) : Emit String := do
  let params := capturedString r ++ (if r.capturesFunction then [callbackTy] else []) ++ ["String"]
  let text := s!"x{params.length - 1}"
  let body ← match r with
    | .pass => throw "no lifted callback in a pass-through"
    | .forward t => do
      let fn := s!"x{(capturedString r).length}"
      pure (s!"({fn}.clone())(" ++ (← transformExpr t text) ++ ", host)?")
    | .writer site => hostCall "write-file" "write_file" site ["x0", text]
    | .localSink sink => sinkExpr sink text
  return HandlerArtifact.function 3 params "()" body

private def clauseDef (f : Factory) : Emit String := do
  let r := f.reply
  let params := capturedString r ++ [callbackTy,contTy]
  let cb := s!"x{(capturedString r).length}.clone()"
  let mut stmts := ""
  for (out,text) in f.before do
    let expr ← sinkExpr out (← lit text)
    stmts := stmts ++ "    std::mem::drop(" ++ expr ++ ");\n"
  let captures := (if r.capturesString then ["x0"] else []) ++
    (if r.capturesFunction then [cb] else [])
  let value ← if r.hasLambda then closure callbackTy 3 1 captures else pure cb
  let resume := s!"(x{params.length - 1}).resume({value}, host)?"
  let body := if stmts.isEmpty then resume else "{\n" ++ stmts ++ "    " ++ resume ++ "\n}"
  return HandlerArtifact.function 2 params callbackTy body

private def factoryDef (f : Factory) : Emit String := do
  let clause ← closure handlerTy 2 2 (if f.reply.capturesString then ["x0"] else [])
  let fn ← closure callbackTy 0 1 []
  let arg ← temp
  let body := "{ let frame = HandlerFrame { op0: Some(" ++ clause ++
    "), ..Default::default() }; host.handle(frame, |host| Ok({ let " ++ arg ++ " = " ++ fn ++
    s!"; host.perform(\"{f.key}\", |frame| frame.op0.clone(), |handler, k, host| handler({arg}, k, host))? " ++
    "}))? }"
  return HandlerArtifact.function 1 ["String"] callbackTy body

private def outputDef (out : Sink) : Emit String := do
  return HandlerArtifact.function 0 ["String"] "()" (← sinkExpr out "x0")

private def callerDef (c : Caller) (id : Nat) : Emit String := do
  let p ← inputExpr c.capture
  let text ← inputExpr c.message
  return HandlerArtifact.function id [] "()" s!"(g1({p}, host)?)({text}, host)?"

def render (f : Factory) (caller : Option Caller) (kind : HandlerArtifact.Artifact) :
    Except String String := do
  let id := if f.reply.hasLambda then 4 else 3
  let mut defs := [(f.output, outputDef f.sink), (f.name, factoryDef f)]
  if let some c := caller then defs := (c.name, callerDef c id) :: defs
  let ordered := defs.mergeSort (fun a b => a.1 ≤ b.1)
  let lifted := (if f.reply.hasLambda then [callbackDef f.reply] else []) ++ [clauseDef f]
  let text ← ((lifted ++ ordered.map Prod.snd).mapM (fun defn => defn)).run' 0
  let wrapper ← match kind with
    | .module => pure ""
    | .script => do
      unless caller.any (·.name == "main") do throw "expected main invoking a callback"
      scriptWrapper id
  return HandlerArtifact.support ++ HandlerArtifact.runtime ++ String.join text ++ slotFrame handlerTy false ++ wrapper

private def outputEntry (f : Factory) : Entry where
  name := f.output
  takesArgument := true
  program := fun msg _ => f.sink.run msg (.done .unit)
  source := fun msg _ => interpret 0 (f.sink.run msg (.done .unit))
  correspondence := fun _ _ => lowering_correct _ _
  row := hosts f.sink.effects
  admits := fun msg _ => f.sink.admits msg True.intro (List.Subset.refl _)
  closed := closed_hosts _

private def creationEntry (f : Factory) : Entry where
  name := f.name
  takesArgument := true
  program := fun p _ => f.create p .done
  source := fun p _ => f.source p (.done ⟨f.reply.value f.output p,.unit⟩)
  correspondence := by
    intro p _
    rw [lowering_correct,creation_correct,closure_layout]
    rfl
  row := hosts (beforeEffects f.before)
  admits := fun p _ => f.create_admits p _ (List.Subset.refl _) (fun _ => True.intro)
  closed := closed_hosts _

private def invocationEntry (f : Factory) : Entry where
  name := f.name
  stage := 1
  takesArgument := true
  program := fun p msg =>
    f.reply.dispatch f.sink f.output (f.reply.pack p (.fnVal f.output)) msg
  source := fun p msg => interpret 0 (f.reply.direct f.sink p msg)
  correspondence := by
    intro p msg
    rw [closure_conversion,lowering_correct]
  row := hosts (f.reply.effects f.sink)
  admits := by
    intro p msg
    rw [closure_conversion]
    exact f.reply.admits f.sink p msg (List.Subset.refl _)
  closed := closed_hosts _

private def callerEntry (f : Factory) (c : Caller) : Entry where
  name := c.name
  program := fun _ _ => c.program f
  source := fun _ _ => c.source f
  correspondence := fun _ _ => c.correspondence f
  row := hosts (c.effects f)
  admits := fun _ _ => c.admits f
  closed := closed_hosts _

def prepare (forms : List Tree) : Except String CheckedModule := do
  let decl :: output :: factory :: tail := forms | throw "expected declaration, output and factory"
  let (family,key) ← callbackOperation decl
  let (name,sink) ← readOutput output
  let f ← readFactory key name sink factory
  let caller ← match tail with
    | [] => pure none
    | [form] => some <$> readCaller f.name form
    | _ => throw "expected at most one callback consumer"
  let entries := [outputEntry f, creationEntry f, invocationEntry f] ++
    (caller.toList.map (callerEntry f))
  let names := [family, name, f.name] ++ caller.toList.map Caller.name
  unless names.eraseDups.length == names.length do throw "duplicate name"
  return ⟨entries, render f caller⟩

#print axioms closure_conversion
#print axioms Caller.admits
#print axioms Caller.correspondence
end Risp.HandlerCallbacks
