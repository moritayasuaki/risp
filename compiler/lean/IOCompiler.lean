import IOEffects

/-! The source interpreter builds its argument list by evaluating expressions left to
right. The target uses the Native backend's temporary bindings and applies a host
method or function only once all operands have returned. Indirect calls evaluate
the function expression before the arguments. Both executions expose
requests before a host is chosen, including their locations for error reporting. -/
namespace Risp.IOCompiler
open IOEffects

inductive Val where
  | unit
  | strings (values : List String)
  | bytes (values : List UInt8)
  | words (values : List UInt32)
  | commands (values : List (List String))
  | word (n : UInt32)
  | signed (n : Int64)
  | envMap (entries : List (String × String))
  | str (text : String)
  | boolean (value : Bool)
  | pair (left right : Val)
  | fnVal (name : String)
  | closed (fn saved : Val)
  deriving Repr, DecidableEq, Inhabited

/-- A recoverable host primitive returns a tagged success or error to its caller. -/
structure HostSite where
  offset : Nat
  recover : Bool := false
  deriving Repr, Inhabited, DecidableEq

instance : Coe Nat HostSite := ⟨fun n => ⟨n,false⟩⟩
instance {n : Nat} : OfNat HostSite n := ⟨⟨n,false⟩⟩

inductive ScalarOp where
  | add | isZero | contains | strEq | concat | formatWord | signedGe
  deriving DecidableEq, Repr, Inhabited, BEq

/-- These results carry no callbacks or host requests. -/
inductive Scalar where
  | word (n : UInt32) | text (s : String) | boolean (b : Bool)
def Scalar.val : Scalar → Val
  | .word n => .word n | .text s => .str s | .boolean b => .boolean b

def scalarResult : ScalarOp → List Val → Option Scalar
  | .add, [.word x, .word y] => some (.word (x+y))
  | .isZero, [.word x] => some (.boolean (x == 0))
  | .contains, [.str s, .str needle] => some (.boolean (s.contains needle))
  | .strEq, [.str x, .str y] => some (.boolean (x == y))
  | .concat, [.str x, .str y] => some (.text (x ++ y))
  | .signedGe, [.signed x,.signed y] => some (.boolean (x ≥ y))
  | .formatWord, [.word x] => some (.text (toString x.toNat))
  | _, _ => none

def evalScalar (op : ScalarOp) (vs : List Val) : Tree Val :=
  match scalarResult op vs with
  | some x => .done x.val
  | none => .failed "invalid scalar operands"

mutual
inductive Expr where
  | lit (v : Val)
  | place (id : Nat) (path : List Nat)
  | pair (a b : Expr)
  | close (name rustTy : String) (captures : Args)
  | branch (c y n : Expr)
  | block (body : Expr)
  | bind (id : Nat) (rustTy : String) (rhs rest : Expr)
  | dropThen (rhs rest : Expr)
  | scalar (op : ScalarOp) (args : Args)
  | host (op : Effect) (offset : HostSite) (args : Args)
  | call (name : String) (args : Args)
  | fnVal (name rustTy : String)
  | invoke (callee : Expr) (args : Args)
  deriving Repr, Inhabited
inductive Args where
  | nil
  | cons (head : Expr) (tail : Args)
  deriving Repr, Inhabited
end

inductive Method where
  | stdout | stderr | readLine | nextLine | readFile | writeFile | takeSignal | listDir | envGet | runProcess
  | copyFile | renamePath | removeFile | makeDir | removeDir | glob
  | readFileBytes | writeFileBytes | readStdinBytes | writeStdoutBytes | writeStderrBytes | runPipeline | pipelineBytes
  | fileInfo | unixTime | sleepMs | appendFile | tempFile | runProcessWith | pathWithin | replaceCopy
  deriving Repr, Inhabited, DecidableEq

mutual
inductive Rust where
  | lit (v : Val)
  | place (id : Nat) (path : List Nat)
  | pair (a b : Rust)
  | branch (c y n : Rust)
  | block (body : Rust)
  | bind (id : Nat) (rustTy : String) (rhs rest : Rust)
  | dropThen (rhs rest : Rust)
  | fnVal (name rustTy : String)
  | invoke (plan : Plan)
  deriving Repr, Inhabited
inductive Plan where
  | letArg (rhs : Rust) (next : Plan)
  | scalar (op : ScalarOp)
  | host (method : Method) (offset : HostSite)
  | call (name : String)
  | close (name rustTy : String)
  | indirect
  deriving Repr, Inhabited
end

def method : Effect → Method
  | .print => .stdout
  | .eprint => .stderr
  | .readLine => .readLine
  | .nextLine => .nextLine
  | .readFile => .readFile
  | .writeFile => .writeFile
  | .signalPending => .takeSignal
  | .listDir => .listDir
  | .envGet => .envGet
  | .runProcess => .runProcess
  | .copyFile => .copyFile
  | .renamePath => .renamePath
  | .removeFile => .removeFile
  | .makeDir => .makeDir
  | .removeDir => .removeDir
  | .glob => .glob
  | .readFileBytes => .readFileBytes
  | .writeFileBytes => .writeFileBytes
  | .readStdinBytes => .readStdinBytes
  | .writeStdoutBytes => .writeStdoutBytes
  | .writeStderrBytes => .writeStderrBytes
  | .runPipeline => .runPipeline
  | .pipelineBytes => .pipelineBytes
  | .fileInfo => .fileInfo
  | .unixTime => .unixTime
  | .sleepMs => .sleepMs
  | .appendFile => .appendFile
  | .tempFile => .tempFile
  | .runProcessWith => .runProcessWith
  | .replaceCopy => .replaceCopy
  | .pathWithin => .pathWithin

mutual
def compile : Expr → Rust
  | .lit v => .lit v
  | .place i p => .place i p
  | .pair a b => .pair (compile a) (compile b)
  | .close name ty caps => .invoke (compileArgs caps (.close name ty))
  | .branch c y n => .branch (compile c) (compile y) (compile n)
  | .block e => .block (compile e)
  | .bind i ty a b => .bind i ty (compile a) (compile b)
  | .dropThen a b => .dropThen (compile a) (compile b)
  | .scalar op args => .invoke (compileArgs args (.scalar op))
  | .host op site args => .invoke (compileArgs args (.host (method op) site))
  | .call name args => .invoke (compileArgs args (.call name))
  | .fnVal name ty => .fnVal name ty
  | .invoke callee args => .invoke (.letArg (compile callee) (compileArgs args .indirect))
def compileArgs : Args → Plan → Plan
  | .nil, final => final
  | .cons a as, final => .letArg (compile a) (compileArgs as final)
end

abbrev Env := List (Nat × Val)
abbrev Dispatch := String → List Val → Tree Val

/-- Hidden arguments are captured in declaration order. -/
def packClosure (name : String) (caps : List Val) : Val := caps.foldl Val.closed (.fnVal name)

def applyFn (dispatch : Dispatch) : Val → List Val → Tree Val
  | .fnVal name, args => dispatch name args
  | .closed fn saved, args => applyFn dispatch fn (saved::args)
  | _, _ => .failed "callee is not a function"

def project : Val → List Nat → Tree Val
  | v, [] => .done v
  | .pair l _, 0 :: p => project l p
  | .pair _ r, 1 :: p => project r p
  | _, _ => .failed "invalid field"

def lookup (env : Env) (id : Nat) (p : List Nat) : Tree Val :=
  match env.lookup id with
  | some v => project v p
  | none => .failed "unbound local"

def choose (v : Val) (yes no : Unit → Tree Val) : Tree Val :=
  match v with
  | .boolean true => yes ()
  | .boolean false => no ()
  | _ => .failed "condition is not Bool"

def tagged (ok : Bool) (value : Val) (message : String) : Val :=
  .pair (.boolean ok) (.pair value (.str message))

def deliver (site : HostSite) (q : Request) (neutral : Val) (encode : Reply q → Val) : Tree Val :=
  if site.recover then
    .ask (.attempt q) (fun
      | .ok r => .done (tagged true (encode r) "")
      | .error message => .done (tagged false neutral message)) (some site.offset)
  else .ask q (fun r => .done (encode r)) (some site.offset)

def optionalText (x : Bool × String) : Val := .pair (.boolean x.1) (.str x.2)
def processValue (x : UInt32 × String × String) : Val := .pair (.word x.1) (.pair (.str x.2.1) (.str x.2.2))

def fileInfoValue (r : String × Int64 × Int64) : Val := .pair (.str r.1) (.pair (.signed r.2.1) (.signed r.2.2))

def pipelineValue (r : List UInt32 × List UInt8) : Val := .pair (.words r.1) (.bytes r.2)

/-- Source primitives issue one host request after evaluating their operands. -/
def primitive (site : HostSite) : Effect → List Val → Tree Val
  | .print, [.str s] => deliver site (.print s) .unit (fun _ => .unit)
  | .eprint, [.str s] => deliver site (.eprint s) .unit (fun _ => .unit)
  | .readLine, [] => deliver site .readLine (.str "") .str
  | .nextLine, [] => deliver site .nextLine (optionalText (false, "")) optionalText
  | .readFile, [.str path] => deliver site (.readFile path) (.str "") .str
  | .writeFile, [.str path, .str text] => deliver site (.writeFile path text) .unit (fun _ => .unit)
  | .signalPending, [] => deliver site .signalPending (.boolean false) .boolean
  | .listDir, [.str path] => deliver site (.listDir path) (.strings []) .strings
  | .envGet, [.str name] => deliver site (.envGet name) (optionalText (false, "")) optionalText
  | .runProcess, [.str name, .strings argv] => deliver site (.runProcess name argv) (processValue (0, "", "")) processValue
  | .copyFile, [.str src, .str dst] => deliver site (.copyFile src dst) .unit (fun _ => .unit)
  | .renamePath, [.str src, .str dst] => deliver site (.renamePath src dst) .unit (fun _ => .unit)
  | .removeFile, [.str path] => deliver site (.removeFile path) .unit (fun _ => .unit)
  | .makeDir, [.str path] => deliver site (.makeDir path) .unit (fun _ => .unit)
  | .removeDir, [.str path] => deliver site (.removeDir path) .unit (fun _ => .unit)
  | .glob, [.str base, .str pattern] => deliver site (.glob base pattern) (.strings []) .strings
  | .readFileBytes, [.str path] => deliver site (.readFileBytes path) (.bytes []) .bytes
  | .writeFileBytes, [.str path, .bytes b] => deliver site (.writeFileBytes path b) .unit (fun _ => .unit)
  | .readStdinBytes, [.word n] => deliver site (.readStdinBytes n) (.bytes []) .bytes
  | .writeStdoutBytes, [.bytes b] => deliver site (.writeStdoutBytes b) .unit (fun _ => .unit)
  | .writeStderrBytes, [.bytes b] => deliver site (.writeStderrBytes b) .unit (fun _ => .unit)
  | .runPipeline, [.commands cmds, .str src, .str dst] => deliver site (.runPipeline cmds src dst) (.words []) .words
  | .pipelineBytes, [.commands cmds, .bytes b] => deliver site (.pipelineBytes cmds b) (pipelineValue ([], [])) pipelineValue
  | .fileInfo, [.str path] => deliver site (.fileInfo path) (fileInfoValue ("",0,0)) fileInfoValue
  | .unixTime, [] => deliver site .unixTime (.signed 0) .signed
  | .sleepMs, [.word ms] => deliver site (.sleepMs ms) .unit (fun _ => .unit)
  | .appendFile, [.str path,.str text] => deliver site (.appendFile path text) .unit (fun _ => .unit)
  | .tempFile, [] => deliver site .tempFile (.str "") .str
  | .runProcessWith, [.str p,.strings argv,.str cwd,.envMap env,.word ms] =>
    deliver site (.runProcessWith p argv cwd env ms) (processValue (0,"","")) processValue
  | .replaceCopy, [.str src,.str dst] => deliver site (.replaceCopy src dst) .unit (fun _ => .unit)
  | .pathWithin, [.str p,.str root] => deliver site (.pathWithin p root) (.boolean false) .boolean
  | _, _ => .failed "invalid host operands"

/-- Native methods report a failure through either the ordinary diagnostic or the result pair. -/
def invokeMethod (site : HostSite) : Method → List Val → Tree Val
  | .stdout, [.str s] => deliver site (.print s) .unit (fun _ => .unit)
  | .stderr, [.str s] => deliver site (.eprint s) .unit (fun _ => .unit)
  | .readLine, [] => deliver site .readLine (.str "") .str
  | .nextLine, [] => deliver site .nextLine (optionalText (false, "")) optionalText
  | .readFile, [.str path] => deliver site (.readFile path) (.str "") .str
  | .writeFile, [.str path, .str text] => deliver site (.writeFile path text) .unit (fun _ => .unit)
  | .takeSignal, [] => deliver site .signalPending (.boolean false) .boolean
  | .listDir, [.str path] => deliver site (.listDir path) (.strings []) .strings
  | .envGet, [.str name] => deliver site (.envGet name) (optionalText (false, "")) optionalText
  | .runProcess, [.str name, .strings argv] => deliver site (.runProcess name argv) (processValue (0, "", "")) processValue
  | .copyFile, [.str src, .str dst] => deliver site (.copyFile src dst) .unit (fun _ => .unit)
  | .renamePath, [.str src, .str dst] => deliver site (.renamePath src dst) .unit (fun _ => .unit)
  | .removeFile, [.str path] => deliver site (.removeFile path) .unit (fun _ => .unit)
  | .makeDir, [.str path] => deliver site (.makeDir path) .unit (fun _ => .unit)
  | .removeDir, [.str path] => deliver site (.removeDir path) .unit (fun _ => .unit)
  | .glob, [.str base, .str pattern] => deliver site (.glob base pattern) (.strings []) .strings
  | .readFileBytes, [.str path] => deliver site (.readFileBytes path) (.bytes []) .bytes
  | .writeFileBytes, [.str path, .bytes b] => deliver site (.writeFileBytes path b) .unit (fun _ => .unit)
  | .readStdinBytes, [.word n] => deliver site (.readStdinBytes n) (.bytes []) .bytes
  | .writeStdoutBytes, [.bytes b] => deliver site (.writeStdoutBytes b) .unit (fun _ => .unit)
  | .writeStderrBytes, [.bytes b] => deliver site (.writeStderrBytes b) .unit (fun _ => .unit)
  | .runPipeline, [.commands cmds, .str src, .str dst] => deliver site (.runPipeline cmds src dst) (.words []) .words
  | .pipelineBytes, [.commands cmds, .bytes b] => deliver site (.pipelineBytes cmds b) (pipelineValue ([], [])) pipelineValue
  | .fileInfo, [.str path] => deliver site (.fileInfo path) (fileInfoValue ("",0,0)) fileInfoValue
  | .unixTime, [] => deliver site .unixTime (.signed 0) .signed
  | .sleepMs, [.word ms] => deliver site (.sleepMs ms) .unit (fun _ => .unit)
  | .appendFile, [.str path,.str text] => deliver site (.appendFile path text) .unit (fun _ => .unit)
  | .tempFile, [] => deliver site .tempFile (.str "") .str
  | .runProcessWith, [.str p,.strings argv,.str cwd,.envMap env,.word ms] =>
    deliver site (.runProcessWith p argv cwd env ms) (processValue (0,"","")) processValue
  | .replaceCopy, [.str src,.str dst] => deliver site (.replaceCopy src dst) .unit (fun _ => .unit)
  | .pathWithin, [.str p,.str root] => deliver site (.pathWithin p root) (.boolean false) .boolean
  | _, _ => .failed "invalid host operands"

theorem method_correct (site : HostSite) (op : Effect) (vs : List Val) :
    invokeMethod site (method op) vs = primitive site op vs := by
  cases op <;> cases vs with
  | nil => rfl
  | cons a rest => cases a <;> try rfl
                   all_goals cases rest with
                     | nil => rfl
                     | cons b rest' => cases b <;> try rfl
                                       all_goals cases rest' with
                                         | nil => rfl
                                         | cons c tail => cases c <;> try rfl
                                                          all_goals cases tail with
                                                            | nil => rfl
                                                            | cons d more => cases d <;> try rfl
                                                                             all_goals cases more with
                                                                               | nil => rfl
                                                                               | cons e last => cases e <;> cases last <;> rfl

mutual
def evalExpr (dispatch : Dispatch) (env : Env) : Expr → Tree Val
  | .lit v => .done v
  | .place i p => lookup env i p
  | .pair a b => (evalExpr dispatch env a).bind fun x =>
      (evalExpr dispatch env b).bind fun y => .done (.pair x y)
  | .close name _ caps => (evalArgs dispatch env caps).bind fun vs => .done (packClosure name vs)
  | .branch c y n => (evalExpr dispatch env c).bind fun v =>
      choose v (fun _ => evalExpr dispatch env y) (fun _ => evalExpr dispatch env n)
  | .block e => evalExpr dispatch env e
  | .bind i _ rhs rest => (evalExpr dispatch env rhs).bind fun v => evalExpr dispatch ((i,v)::env) rest
  | .dropThen rhs rest => (evalExpr dispatch env rhs).bind fun _ => evalExpr dispatch env rest
  | .scalar op args => (evalArgs dispatch env args).bind (evalScalar op)
  | .host op site args => (evalArgs dispatch env args).bind (primitive site op)
  | .call name args => (evalArgs dispatch env args).bind (dispatch name)
  | .fnVal name _ => .done (.fnVal name)
  | .invoke callee args => (evalExpr dispatch env callee).bind fun v =>
      (evalArgs dispatch env args).bind (applyFn dispatch v)
def evalArgs (dispatch : Dispatch) (env : Env) : Args → Tree (List Val)
  | .nil => .done []
  | .cons a as => (evalExpr dispatch env a).bind fun v =>
      (evalArgs dispatch env as).bind fun vs => .done (v :: vs)
end

mutual
def execRust (dispatch : Dispatch) (env : Env) : Rust → Tree Val
  | .lit v => .done v
  | .place i p => lookup env i p
  | .pair a b => (execRust dispatch env a).bind fun x =>
      (execRust dispatch env b).bind fun y => .done (.pair x y)
  | .branch c y n => (execRust dispatch env c).bind fun v =>
      choose v (fun _ => execRust dispatch env y) (fun _ => execRust dispatch env n)
  | .block e => execRust dispatch env e
  | .bind i _ rhs rest => (execRust dispatch env rhs).bind fun v => execRust dispatch ((i,v)::env) rest
  | .dropThen rhs rest => (execRust dispatch env rhs).bind fun _ => execRust dispatch env rest
  | .fnVal name _ => .done (.fnVal name)
  | .invoke plan => execPlan dispatch env plan []
/-- Each initializer runs while the previous temporaries retain their values.
The final application passes those values in binding order. -/
def execPlan (dispatch : Dispatch) (env : Env) : Plan → List Val → Tree Val
  | .letArg rhs next, revArgs => (execRust dispatch env rhs).bind fun v =>
      execPlan dispatch env next (v :: revArgs)
  | .scalar op, revArgs => evalScalar op revArgs.reverse
  | .host m site, revArgs => invokeMethod site m revArgs.reverse
  | .call name, revArgs => dispatch name revArgs.reverse
  | .close name _, revArgs => .done (packClosure name revArgs.reverse)
  | .indirect, revArgs => match revArgs.reverse with
    | fn :: args => applyFn dispatch fn args
    | _ => .failed "callee is not a function"
end

/-- `depth` bounds nested calls only. The tree retains all requests issued up
through the cutoff, so increasing the bound compares observable prefixes as well
as completed calls. -/
structure Decl where
  params : List Nat
  body : Expr
  deriving Repr, Inhabited
structure TargetDecl where
  params : List Nat
  body : Rust
  deriving Repr, Inhabited
abbrev Program := String → Option Decl
abbrev TargetProgram := String → Option TargetDecl

def compileDecl (d : Decl) : TargetDecl := ⟨d.params, compile d.body⟩
def compileProgram (p : Program) : TargetProgram := fun name => (p name).map compileDecl

def source (p : Program) : Nat → Dispatch
  | 0, _, _ => .cutoff
  | depth+1, name, vs => match p name with
    | none => .failed "unknown function"
    | some d => if d.params.length == vs.length then
        evalExpr (source p depth) (d.params.zip vs) d.body
      else .failed "wrong arity"

def native (p : TargetProgram) : Nat → Dispatch
  | 0, _, _ => .cutoff
  | depth+1, name, vs => match p name with
    | none => .failed "unknown function"
    | some d => if d.params.length == vs.length then
        execRust (native p depth) (d.params.zip vs) d.body
      else .failed "wrong arity"

mutual
theorem compile_correct (d : Dispatch) (e : Expr) (env : Env) :
    execRust d env (compile e) = evalExpr d env e := by
  cases e with
  | lit | place | fnVal => rfl
  | pair a b => simp [compile, execRust, evalExpr, compile_correct d a, compile_correct d b]
  | branch c y n => simp [compile, execRust, evalExpr, compile_correct d c, compile_correct d y, compile_correct d n]
  | block a => exact compile_correct d a env
  | bind i ty a b => simp [compile, execRust, evalExpr, compile_correct d a, compile_correct d b]
  | dropThen a b => simp [compile, execRust, evalExpr, compile_correct d a, compile_correct d b]
  | host op site args => simp [compile, execRust, compileArgs_correct d args, execPlan, evalExpr, method_correct]
  | scalar _ args | call _ args | close _ _ args => simp [compile, execRust, compileArgs_correct d args, execPlan, evalExpr]
  | invoke callee args =>
    simp only [compile, execRust, execPlan, compile_correct d callee, evalExpr]
    congr 1
    funext v
    rw [compileArgs_correct]
    congr 1
    funext vs
    simp [execPlan]
theorem compileArgs_correct (d : Dispatch) (as : Args) (env : Env) (k : Plan) (revArgs : List Val) :
    execPlan d env (compileArgs as k) revArgs = (evalArgs d env as).bind
      (fun vs => execPlan d env k (vs.reverse ++ revArgs)) := by
  cases as with
  | nil => rfl
  | cons a as => simp [compileArgs, execPlan, evalArgs, compile_correct d a,
      compileArgs_correct d as, Tree.bind_assoc, List.append_assoc]
end

/-- Equality before choosing a host: both computations expose the same next
request, accept the same reply, and continue identically after that reply. -/
theorem native_eq_source (p : Program) (depth : Nat) :
    native (compileProgram p) depth = source p depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    funext name vs
    cases hf : p name with
    | none => simp [native, source, compileProgram, hf]
    | some d => simp [native, source, compileProgram, compileDecl, hf, ih, compile_correct]

/-- Interpreted and compiled invocations agree on result or error and complete
host state for every handler, including handlers that modify state before failing. -/
theorem run_equiv (p : Program) (depth : Nat) (name : String) (vs : List Val)
    (h : Handler σ) (s : σ) :
    run h (native (compileProgram p) depth name vs) s = run h (source p depth name vs) s := by
  rw [native_eq_source]

end Risp.IOCompiler
