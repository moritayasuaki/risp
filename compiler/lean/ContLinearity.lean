import IOCEK
import IOObservations

/-! Explicit unary CPS, with a separate ordinary data/effect language. The Bool
index records one owned continuation parameter. Only a tail transfer or a
forwarding tail call can finish a body at index true. A nested fresh call runs
synchronously and its lifted callback receives the saved values before the
argument. Token identifiers are observations, never a dynamic permission check. -/
namespace Risp.ContLinear
open IOCompiler IOEffects

inductive Code : Bool → Type where
  | ret (e : Expr) : Code false
  | resume (site : Nat) (e : Expr) : Code true
  | branch (test : Expr) (yes no : Code b) : Code b
  | bind (id : Nat) (rhs : Code false) (rest : Code b) : Code b
  | call (name : String) (args : Args) : Code false
  | fresh (name : String) (args : Args) (site : Nat) (captures : Args) (target : String) : Code false
  | forward (name : String) (args : Args) : Code true
  | freshVia (callee : Expr) (args : Args) (site : Nat) (captures : Args) (target : String) : Code false
  | forwardVia (callee : Expr) (args : Args) : Code true
  deriving Repr

structure Decl (b : Bool) where
  params : List Nat
  body : Code b
  deriving Repr

structure Module where
  ordinary : String → Option (Decl false)
  cps : String → Option (Decl true)
  basis : Program := fun _ => none

/-- Control outcomes are typed. Ordinary code yields a value. A CPS body can
only complete through a transfer of the supplied argument. The new scope
constructor keeps the continuation body separate from the callee. -/
inductive Behavior : Bool → Type where
  | done (v : Val) : Behavior false
  | transfer (site : Nat) (v : Val) : Behavior true
  | failed (reason : String) : Behavior b
  | cutoff : Behavior b
  | ask (q : Request) (answer : Reply q → Behavior b) (site : Option Nat) : Behavior b
  | scope (site : Nat) (callee : Behavior true) (after : Val → Behavior b) : Behavior b

def liftIO (t : Tree α) (f : α → Behavior b) : Behavior b :=
  match t with
  | .done v => f v
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q k site => .ask q (fun r => liftIO (k r) f) site

def thenDo (t : Behavior a) (f : Val → Behavior b) (ordinary : a = false := by rfl) : Behavior b :=
  match t with
  | .done v => f v
  | .transfer .. => nomatch ordinary
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q k site => .ask q (fun r => thenDo (k r) f ordinary) site
  | .scope site child after => .scope site child (fun x => thenDo (after x) f ordinary)

abbrev Calls (b : Bool) := String → List Val → Behavior b

/-- A reusable function value holds only ordinary captured data. Its calling
convention selects an ordinary or CPS entry table. In the CPS convention the
current slot passes to the selected body outside the ordinary argument list. -/
def applyValue (dispatch : Calls b) : Val → List Val → Behavior b
  | .fnVal name, vs => dispatch name vs
  | .closed f saved, vs => applyValue dispatch f (saved :: vs)
  | _, _ => .failed "callee is not a function"

private theorem apply_fold (r : Calls b) (captures : List Val) (f : Val) (vs : List Val) :
    applyValue r (captures.foldl Val.closed f) vs = applyValue r f (captures ++ vs) := by
  induction captures generalizing f vs with
  | nil => rfl
  | cons v cs ih => simp only [List.foldl_cons, ih, applyValue, List.cons_append]

theorem apply_closure (r : Calls b) (name : String) (captures args : List Val) :
    applyValue r (packClosure name captures) args = r name (captures ++ args) :=
  apply_fold r captures (.fnVal name) args

mutual
/-- Evaluate every ordinary subexpression against the module's ordinary call
table. In particular, a call nested inside a resume argument may itself enter
CPS and produce control events before the outer resumption. -/
def sourceValue (r : Calls false) (env : Env) : Expr → (Val → Behavior b) → Behavior b
  | .lit v, k => k v
  | .place i path, k => liftIO (IOCompiler.lookup env i path) k
  | .fnVal f _, k => k (.fnVal f)
  | .close f _ caps, k => sourceArgs r env caps fun vs => k (packClosure f vs)
  | .pair a e, k => sourceValue r env a fun x => sourceValue r env e fun y => k (.pair x y)
  | .branch c y n, k => sourceValue r env c fun
      | .boolean true => sourceValue r env y k
      | .boolean false => sourceValue r env n k
      | _ => .failed "condition is not Bool"
  | .block body, k => sourceValue r env body k
  | .bind i _ rhs rest, k => sourceValue r env rhs fun v => sourceValue r ((i,v)::env) rest k
  | .dropThen rhs rest, k => sourceValue r env rhs fun _ => sourceValue r env rest k
  | .scalar op xs, k => sourceArgs r env xs fun vs => liftIO (evalScalar op vs) k
  | .host op site xs, k => sourceArgs r env xs fun vs => liftIO (primitive site op vs) k
  | .call f xs, k => sourceArgs r env xs fun vs => thenDo (r f vs) k
  | .invoke callee xs, k => sourceValue r env callee fun f =>
      sourceArgs r env xs fun vs => thenDo (applyValue r f vs) k
def sourceArgs (r : Calls false) (env : Env) : Args → (List Val → Behavior b) → Behavior b
  | .nil, k => k []
  | .cons e xs, k => sourceValue r env e fun v => sourceArgs r env xs fun vs => k (v :: vs)
end

def eval (regular : Calls false) (linear : Calls true) (env : Env) : Code b → Behavior b
  | .ret e => sourceValue regular env e .done
  | .resume site e => sourceValue regular env e (.transfer site)
  | .branch test yes no => sourceValue regular env test fun
      | .boolean true => eval regular linear env yes
      | .boolean false => eval regular linear env no
      | _ => .failed "expected Bool"
  | .bind id rhs rest => thenDo (eval regular linear env rhs)
      (fun x => eval regular linear ((id,x)::env) rest)
  | .call name args => sourceArgs regular env args (regular name)
  | .fresh name args site caps target => sourceArgs regular env args fun vs =>
      sourceArgs regular env caps fun saved =>
        .scope site (linear name vs) (fun x => regular target (saved ++ [x]))
  | .forward name args => sourceArgs regular env args (linear name)
  | .freshVia callee args site caps target => sourceValue regular env callee fun f =>
      sourceArgs regular env args fun vs => sourceArgs regular env caps fun saved =>
        .scope site (applyValue linear f vs) (fun x => regular target (saved ++ [x]))
  | .forwardVia callee args => sourceValue regular env callee fun f =>
      sourceArgs regular env args (applyValue linear f)

def lookup (m : Module) : (b : Bool) → String → Option (Decl b)
  | false => m.ordinary
  | true => m.cps

private def externalCall (d : Dispatch) : (b : Bool) → Calls b
  | false, name, vs => liftIO (d name vs) .done
  | true, _, _ => .failed "unknown function"

def source (m : Module) (data : Dispatch) : Nat → (b : Bool) → Calls b
  | 0, _, _, _ => .cutoff
  | n+1, b, name, vs => match lookup m b name with
    | none => externalCall data b name vs
    | some d => if d.params.length == vs.length then
        eval (source m data n false) (source m data n true) (d.params.zip vs) d.body
      else .failed "wrong arity"

/-- Native operand temporaries are accumulated in reverse evaluation order.
The terminal target instruction either jumps, forwards the owned slot, or
allocates a closure and moves it into the final argument slot. -/
inductive Operands where
  | endArgs
  | letArg (rhs : Rust) (rest : Operands)

inductive Native : Bool → Type where
  | value (e : Rust) : Native false
  | moveCall (site : Nat) (argument : Rust) : Native true
  | test (e : Rust) (yes no : Native b) : Native b
  | letTemp (id : Nat) (rhs : Native false) (rest : Native b) : Native b
  | invoke (name : String) (args : Operands) : Native false
  | boxCall (name : String) (args : Operands) (site : Nat) (captures : Operands)
      (target : String) : Native false
  | tailJump (name : String) (args : Operands) : Native true
  | boxIndirect (callee : Rust) (args : Operands) (site : Nat) (captures : Operands)
      (target : String) : Native false
  | tailIndirect (callee : Rust) (args : Operands) : Native true

def lowerArgs : Args → Operands
  | .nil => .endArgs
  | .cons x xs => .letArg (compile x) (lowerArgs xs)

def lower : Code b → Native b
  | .ret e => .value (compile e)
  | .resume site e => .moveCall site (compile e)
  | .branch e p q => .test (compile e) (lower p) (lower q)
  | .bind i v k => .letTemp i (lower v) (lower k)
  | .call f args => .invoke f (lowerArgs args)
  | .fresh f args site caps target => .boxCall f (lowerArgs args) site (lowerArgs caps) target
  | .forward f args => .tailJump f (lowerArgs args)
  | .freshVia f args site caps target =>
      .boxIndirect (compile f) (lowerArgs args) site (lowerArgs caps) target
  | .forwardVia f args => .tailIndirect (compile f) (lowerArgs args)

mutual
/-- Target expressions execute the emitted argument plan and accumulate
temporaries in reverse evaluation order. Indirect application gets its callee
from the first evaluated temporary. -/
def targetValue (r : Calls false) (env : Env) : Rust → (Val → Behavior b) → Behavior b
  | .lit v, k => k v
  | .place i path, k => liftIO (IOCompiler.lookup env i path) k
  | .fnVal f _, k => k (.fnVal f)
  | .pair a e, k => targetValue r env a fun x => targetValue r env e fun y => k (.pair x y)
  | .branch c y n, k => targetValue r env c fun
      | .boolean true => targetValue r env y k
      | .boolean false => targetValue r env n k
      | _ => .failed "condition is not Bool"
  | .block body, k => targetValue r env body k
  | .bind i _ rhs rest, k => targetValue r env rhs fun v => targetValue r ((i,v)::env) rest k
  | .dropThen rhs rest, k => targetValue r env rhs fun _ => targetValue r env rest k
  | .invoke plan, k => targetPlan r env plan [] k
def targetPlan (r : Calls false) (env : Env) : Plan → List Val → (Val → Behavior b) → Behavior b
  | .letArg rhs rest, rev, k => targetValue r env rhs fun v => targetPlan r env rest (v :: rev) k
  | .scalar op, rev, k => liftIO (evalScalar op rev.reverse) k
  | .host op site, rev, k => liftIO (invokeMethod site op rev.reverse) k
  | .call f, rev, k => thenDo (r f rev.reverse) k
  | .close f _, rev, k => k (packClosure f rev.reverse)
  | .indirect, rev, k => match rev.reverse with
      | f :: vs => thenDo (applyValue r f vs) k
      | [] => .failed "callee is not a function"
end

mutual
theorem value_correct (r : Calls false) (e : Expr) (env : Env) (k : Val → Behavior b) :
    targetValue r env (compile e) k = sourceValue r env e k := by
  cases e with
  | lit | place | fnVal => rfl
  | block e => exact value_correct r e env k
  | pair a e | dropThen a e =>
    simp [compile,targetValue,sourceValue,value_correct r a,value_correct r e]
  | branch c y n =>
    simp [compile,targetValue,sourceValue,value_correct r c,value_correct r y,value_correct r n]
  | bind i ty a e =>
    simp [compile,targetValue,sourceValue,value_correct r a,value_correct r e]
  | host op site xs => simp [compile,targetValue,plan_correct r xs,targetPlan,sourceValue,method_correct]
  | scalar _ xs | call _ xs | close _ _ xs =>
    simp [compile,targetValue,plan_correct r xs,targetPlan,sourceValue]
  | invoke f xs =>
    simp [compile,targetValue,targetPlan,value_correct r f,plan_correct r xs,sourceValue]
theorem plan_correct (r : Calls false) (xs : Args) (env : Env) (next : Plan) (rev : List Val)
    (k : Val → Behavior b) :
    targetPlan r env (compileArgs xs next) rev k =
      sourceArgs r env xs (fun vs => targetPlan r env next (vs.reverse ++ rev) k) := by
  cases xs with
  | nil => rfl
  | cons e xs =>
    simp [compileArgs,targetPlan,sourceArgs,value_correct r e,plan_correct r xs,List.append_assoc]
end

def targetArgs (r : Calls false) (env : Env) :
    Operands → List Val → (List Val → Behavior b) → Behavior b
  | .endArgs, rev, k => k rev.reverse
  | .letArg e rest, rev, k => targetValue r env e fun x => targetArgs r env rest (x :: rev) k

theorem lowerArgs_correct (r : Calls false) (env : Env) (xs : Args) (rev : List Val)
    (k : List Val → Behavior b) :
    targetArgs r env (lowerArgs xs) rev k = sourceArgs r env xs (fun vs => k (rev.reverse ++ vs)) := by
  cases xs with
  | nil => simp [lowerArgs,targetArgs,sourceArgs]
  | cons e xs =>
    simp [lowerArgs,targetArgs,sourceArgs,value_correct,lowerArgs_correct r env xs,List.append_assoc]

def exec (regular : Calls false) (linear : Calls true) (env : Env) : Native b → Behavior b
  | .value e => targetValue regular env e .done
  | .moveCall site e => targetValue regular env e (.transfer site)
  | .test cond yes no => targetValue regular env cond fun
      | .boolean true => exec regular linear env yes
      | .boolean false => exec regular linear env no
      | _ => .failed "expected Bool"
  | .letTemp id rhs rest => thenDo (exec regular linear env rhs)
      (fun x => exec regular linear ((id,x)::env) rest)
  | .invoke name args => targetArgs regular env args [] (regular name)
  | .boxCall name args site caps target => targetArgs regular env args [] fun temps =>
      targetArgs regular env caps [] fun saved =>
        .scope site (linear name temps) (fun x => regular target (saved ++ [x]))
  | .tailJump name args => targetArgs regular env args [] (linear name)
  | .boxIndirect callee args site caps target => targetValue regular env callee fun f =>
      targetArgs regular env args [] fun temps => targetArgs regular env caps [] fun saved =>
        .scope site (applyValue linear f temps) (fun x => regular target (saved ++ [x]))
  | .tailIndirect callee args => targetValue regular env callee fun f =>
      targetArgs regular env args [] (applyValue linear f)

theorem lower_correct (r : Calls false) (k : Calls true) (c : Code b) (env : Env) :
    exec r k env (lower c) = eval r k env c := by
  induction c generalizing env <;> simp_all [lower,exec,eval,value_correct,lowerArgs_correct]

structure TargetDecl (b : Bool) where
  slots : List Nat
  body : Native b

abbrev Target := (b : Bool) → String → Option (TargetDecl b)

def lowerModule (m : Module) : Target :=
  fun b f => (lookup m b f).map fun d => ⟨d.params, lower d.body⟩

def nativeRun (p : Target) (d : Dispatch) : Nat → (b : Bool) → Calls b
  | 0, _, _, _ => .cutoff
  | n+1, b, f, args => match p b f with
    | none => externalCall d b f args
    | some target => if target.slots.length == args.length then
        exec (nativeRun p d n false) (nativeRun p d n true) (target.slots.zip args) target.body
      else .failed "wrong arity"

theorem compiler_correct (m : Module) (d : Dispatch) (n : Nat) :
    nativeRun (lowerModule m) d n = source m d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext b f vs
    cases h : lookup m b f <;> simp [nativeRun,lowerModule,source,h,ih,lower_correct]

def interpreted (m : Module) (fuel : Nat) (name : String) (args : List Val) :=
  source m (IOCEK.invoke m.basis fuel) fuel false name args

def compiled (m : Module) (fuel : Nat) (name : String) (args : List Val) :=
  nativeRun (lowerModule m) (IOCompiler.native (compileProgram m.basis) fuel) fuel false name args

theorem same_interactions (m : Module) (fuel : Nat) (name : String) (args : List Val) :
    compiled m fuel name args = interpreted m fuel name args := by
  simp [compiled,interpreted,compiler_correct,IOCEK.invoke_eq_source,native_eq_source]


/-- The input and reply of a host request, and its source position, are
observed in the same stream as allocations and resumptions. -/
inductive Event where
  | host (q : Request) (site : Option Nat) (reply : Except String (Reply q))
  | create (token site : Nat)
  | resume (token site : Nat) (argument : Val)

/-- The control hook exposed by the executable host. The hook can update the
same state that supplies the next I/O reply. Both engines pass only the kind
of transfer and its dynamic identifier to this hook. -/
inductive ControlEvent where
  | create (token : Nat)
  | resume (token : Nat)
  deriving DecidableEq, Repr

abbrev ControlObserver (σ : Type) := ControlEvent → σ → σ
def passive : ControlObserver σ := fun _ s => s

structure Report (σ : Type) where
  events : List Event
  result : Option (Except String Val)
  state : σ
  nextId : Nat

def Report.prepend (es : List Event) (r : Report σ) : Report σ :=
  { r with events := es ++ r.events }

def Slot : Bool → Type
  | false => Unit
  | true => Nat

/-- IDs are allocated in evaluation order, even when the same source site
runs many times. Ordinary stack frames have no access to the owned slot.
Failures and cutoffs retain all prior observations and the final host state. -/
def observe (host : Handler σ) (t : Behavior b) (slot : Slot b) (next : Nat) (s : σ)
    (control : ControlObserver σ := passive) : Report σ :=
  match t with
  | .done v => ⟨[], some (.ok v), s, next⟩
  | .transfer site v => ⟨[.resume slot site v], some (.ok v), control (.resume slot) s, next⟩
  | .failed e => ⟨[], some (.error e), s, next⟩
  | .cutoff => ⟨[], none, s, next⟩
  | .ask q send site =>
    let (ans, s') := host q s
    match ans with
    | .ok x => .prepend [.host q site (.ok x)] (observe host (send x) slot next s' control)
    | .error msg => ⟨[.host q site (.error msg)], some (.error (locatedError q site msg)), s', next⟩
  | .scope site body after =>
    if next < UInt64.size - 1 then
      let r := observe host body next (next+1) (control (.create next) s) control
      match r.result with
      | some (.ok x) => .prepend (.create next site :: r.events) (observe host (after x) slot r.nextId r.state control)
      | _ => .prepend [.create next site] r
    else ⟨[], some (.error "continuation identifier exhausted"), s, next⟩

def hit (id token : Nat) := if id = token then 1 else 0

def creates (id : Nat) : List Event → Nat
  | [] => 0
  | .create token _ :: es => hit id token + creates id es
  | _ :: es => creates id es

def resumes (id : Nat) : List Event → Nat
  | [] => 0
  | .resume token _ _ :: es => hit id token + resumes id es
  | _ :: es => resumes id es

@[simp] theorem creates_append (id : Nat) (xs ys : List Event) :
    creates id (xs ++ ys) = creates id xs + creates id ys := by
  induction xs with
  | nil => simp [creates]
  | cons x xs ih => cases x <;> simp [creates, ih, Nat.add_assoc]

@[simp] theorem resumes_append (id : Nat) (xs ys : List Event) :
    resumes id (xs ++ ys) = resumes id xs + resumes id ys := by
  induction xs with
  | nil => simp [resumes]
  | cons x xs ih => cases x <;> simp [resumes, ih, Nat.add_assoc]

private def mark (id n : Nat) := if id < n then 1 else 0

private theorem mark_succ (id n : Nat) : mark id (n+1) = mark id n + hit id n := by
  unfold mark hit
  split <;> split <;> split <;> omega

private def allowance : (b : Bool) → Slot b → Nat → Nat
  | false, _, _ => 0
  | true, k, id => hit id k

private theorem usage (host : Handler σ) (t : Behavior b) (id : Nat)
    (slot : Slot b) (n : Nat) (s : σ) (control : ControlObserver σ) :
    let r := observe host t slot n s control
    creates id r.events + mark id n = mark id r.nextId ∧
    resumes id r.events + mark id n ≤ mark id r.nextId + allowance b slot id ∧
    (∀ x, r.result = some (.ok x) →
      resumes id r.events + mark id n = mark id r.nextId + allowance b slot id) := by
  induction t generalizing n s with
  | done => simp [observe,creates,resumes,allowance]
  | transfer => simp [observe,creates,resumes,allowance,Nat.add_comm]
  | failed => simp [observe,creates,resumes]
  | cutoff => simp [observe,creates,resumes]
  | ask q f site ih =>
    cases h : host q s with
    | mk reply state =>
      cases reply with
      | error e => simp [observe,h,creates,resumes]
      | ok x => simpa [observe,h,Report.prepend,creates,resumes] using ih x slot n state
  | scope site body after bodyIH afterIH =>
    obtain ⟨c1,r1,ok1⟩ := bodyIH n (n+1) (control (.create n) s)
    have hm := mark_succ id n
    dsimp only
    rw [observe]
    split
    case isFalse => simp [creates,resumes]
    generalize hm' : observe host body n (n+1) (control (.create n) s) control = mid at *
    simp only [allowance] at r1 ok1
    cases h : mid.result with
    | none =>
      simp [h, Report.prepend, creates, resumes]
      omega
    | some out =>
      cases out with
      | error e =>
        simp [h, Report.prepend, creates, resumes]
        omega
      | ok x =>
        obtain ⟨c2,r2,ok2⟩ := afterIH x slot mid.nextId mid.state
        have used := ok1 x h
        simp only [h,Report.prepend,List.cons_append,creates,resumes,creates_append,resumes_append]
        generalize hl : observe host (after x) slot mid.nextId mid.state control = last at *
        refine ⟨by omega, by omega, ?_⟩
        intro y hy
        have := ok2 y hy
        omega

/-- Observe an entire ordinary invocation. The ID supply starts afresh here;
a sequence of invocations can instead thread the initial supply through observe. -/
def report (host : Handler σ) (t : Behavior false) (s : σ)
    (control : ControlObserver σ := passive) : Report σ :=
  observe host t () 0 s control

theorem observed_reports_agree (m : Module) (fuel : Nat) (name : String) (args : List Val)
    (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    report host (compiled m fuel name args) s control =
      report host (interpreted m fuel name args) s control := by
  rw [same_interactions]

theorem reports_agree (m : Module) (fuel : Nat) (name : String) (args : List Val)
    (host : Handler σ) (s : σ) :
    report host (compiled m fuel name args) s = report host (interpreted m fuel name args) s :=
  observed_reports_agree ..

/-- On an error or cutoff, all resumptions still have a matching fresh allocation.
When a call returns normally every allocated token has been resumed exactly once. -/
theorem closed_usage (host : Handler σ) (t : Behavior false) (s : σ) (id : Nat)
    (control : ControlObserver σ := passive) :
    let r := report host t s control
    creates id r.events ≤ 1 ∧ resumes id r.events ≤ creates id r.events ∧
    (∀ x, r.result = some (.ok x) → resumes id r.events = creates id r.events) := by
  obtain ⟨c,r,ok⟩ := usage host t id () 0 s control
  simp only [mark, Nat.not_lt_zero, if_false, Nat.add_zero, allowance] at c r ok
  dsimp only [report]
  rw [c]
  refine ⟨?_,r,ok⟩
  split <;> decide

/-- The incoming live token is never allocated again. Each prefix resumes it
at most once, and every normal return resumes that particular token once. -/
def Forwarded (token : Nat) (r : Report σ) : Prop :=
  creates token r.events = 0 ∧
    (∀ prefixEvents, prefixEvents.IsPrefix r.events → resumes token prefixEvents ≤ 1) ∧
    (∀ x, r.result = some (.ok x) → resumes token r.events = 1)

theorem owned_usage (host : Handler σ) (t : Behavior true) (token next : Nat)
    (live : token < next) (s : σ) (control : ControlObserver σ := passive) :
    Forwarded token (observe host t token next s control) := by
  obtain ⟨allocated, resumed, normal⟩ := usage host t token token next s control
  have prior : mark token next = 1 := if_pos live
  have owns : allowance true token token = 1 := by simp [allowance, hit]
  simp only [prior, owns] at allocated resumed normal
  have bound : mark token (observe host t token next s control).nextId ≤ 1 := by
    unfold mark
    split <;> decide
  refine ⟨by omega, ?_, ?_⟩
  · rintro _ ⟨rest, appendEq⟩
    rw [← appendEq, resumes_append] at resumed
    omega
  · intro x ok
    have := normal x ok
    omega

/-- An indirect tail call transfers the current slot to the selected CPS
function. Callee and argument evaluation, captured arguments, and all I/O
are included in the two reports, even when the target fails or is cut off. -/
theorem indirect_forward (m : Module) (fuel : Nat) (env : Env) (callee : Expr) (args : Args)
    (token next : Nat) (live : token < next) (host : Handler σ) (s : σ)
    (control : ControlObserver σ := passive) :
    let src := source m (IOCEK.invoke m.basis fuel) fuel
    let dst := nativeRun (lowerModule m) (IOCompiler.native (compileProgram m.basis) fuel) fuel
    let interp := eval (src false) (src true) env (.forwardVia callee args)
    let native := exec (dst false) (dst true) env (lower (.forwardVia callee args))
    let r := observe host native token next s control
    r = observe host interp token next s control ∧ Forwarded token r := by
  dsimp only
  simp only [compiler_correct, IOCEK.invoke_eq_source, native_eq_source, lower_correct, true_and]
  exact owned_usage host _ token next live s control

/-- Invoke a first-class function value, including a closure returned from a
previous call. Hidden captured arguments precede the actual arguments. -/
def interpretedCallback (m : Module) (fuel : Nat) (f : Val) (vs : List Val) :=
  applyValue (source m (IOCEK.invoke m.basis fuel) fuel false) f vs

def compiledCallback (m : Module) (fuel : Nat) (f : Val) (vs : List Val) :=
  applyValue (nativeRun (lowerModule m) (IOCompiler.native (compileProgram m.basis) fuel) fuel false) f vs

theorem callback_interactions (m : Module) (fuel : Nat) (f : Val) (vs : List Val) :
    compiledCallback m fuel f vs = interpretedCallback m fuel f vs := by
  simp [compiledCallback,interpretedCallback,compiler_correct,IOCEK.invoke_eq_source,native_eq_source]

/-- This property applies to any closed report, including one that invokes a
returned callback, or that obtains and applies that callback in the same run. -/
def Usage (id : Nat) (r : Report σ) : Prop :=
  creates id r.events ≤ 1 ∧ resumes id r.events ≤ creates id r.events ∧
    (∀ x, r.result = some (.ok x) → resumes id r.events = creates id r.events)

theorem callback_reports (m : Module) (fuel : Nat) (f : Val) (vs : List Val)
    (host : Handler σ) (s : σ) (id : Nat) (control : ControlObserver σ := passive) :
    let result := report host (compiledCallback m fuel f vs) s control
    result = report host (interpretedCallback m fuel f vs) s control ∧ Usage id result := by
  exact ⟨congrArg (fun t => report host t s control) (callback_interactions ..),
    closed_usage host _ s id control⟩

/-- Invoke the returned closure only after a normal factory return. Construction
and application share a host state and a fresh-ID supply, even if either stage
allocates continuations or causes I/O before failing. -/
theorem factory_session (m : Module) (creationDepth invocationDepth : Nat) (factory : String)
    (params args : List Val) (host : Handler σ) (s : σ) (id : Nat)
    (control : ControlObserver σ := passive) :
    let native := thenDo (compiled m creationDepth factory params)
      (fun f => compiledCallback m invocationDepth f args)
    let interp := thenDo (interpreted m creationDepth factory params)
      (fun f => interpretedCallback m invocationDepth f args)
    report host native s control = report host interp s control ∧ Usage id (report host native s control) := by
  dsimp only
  rw [same_interactions]
  simp only [callback_interactions, true_and, eq_self]
  exact closed_usage host _ s id control

/-- Finite observations of a possibly recursive program. A prefix may end at
any individual request or resumption; a call-depth cutoff itself is silent. -/
def FinitePrefix (run : Nat → Behavior false) (host : Handler σ) (s : σ) (trace : List Event)
    (control : ControlObserver σ := passive) : Prop :=
  ∃ depth, trace.IsPrefix (report host (run depth) s control).events

/-- A normal completion has a finite witness and a particular returned value. -/
def NormalRun (run : Nat → Behavior false) (host : Handler σ) (s : σ) (r : Report σ)
    (control : ControlObserver σ := passive) : Prop :=
  ∃ depth v, report host (run depth) s control = r ∧ r.result = some (.ok v)

theorem at_most_once {run : Nat → Behavior false} {host : Handler σ} {s : σ} {trace : List Event}
    {control : ControlObserver σ} (segment : FinitePrefix run host s trace control) (id : Nat) : resumes id trace ≤ 1 := by
  obtain ⟨d,tail,h⟩ := segment
  obtain ⟨c,r,_⟩ := closed_usage host (run d) s id control
  have le := Nat.le_trans r c
  rw [← h, resumes_append] at le
  omega

theorem exactly_once {run : Nat → Behavior false} {host : Handler σ} {s : σ} {r : Report σ}
    {control : ControlObserver σ} (normal : NormalRun run host s r control) (id : Nat) (allocated : 0 < creates id r.events) :
    creates id r.events = 1 ∧ resumes id r.events = 1 := by
  obtain ⟨d,v,rfl,ok⟩ := normal
  obtain ⟨c,_,same⟩ := closed_usage host (run d) s id control
  have := same v ok
  omega

theorem same_prefixes (m : Module) (name : String) (args : List Val) (host : Handler σ)
    (s : σ) (trace : List Event) (control : ControlObserver σ := passive) :
    FinitePrefix (fun n => compiled m n name args) host s trace control ↔
      FinitePrefix (fun n => interpreted m n name args) host s trace control := by
  simp only [same_interactions]

theorem same_normal_runs (m : Module) (name : String) (args : List Val) (host : Handler σ)
    (s : σ) (r : Report σ) (control : ControlObserver σ := passive) :
    NormalRun (fun n => compiled m n name args) host s r control ↔
      NormalRun (fun n => interpreted m n name args) host s r control := by
  simp only [same_interactions]


/-- A larger depth can replace a cutoff with more work. All already chosen
host and control actions are preserved, including their sites and values. -/
inductive Extends : Behavior b → Behavior b → Prop where
  | cutoff (t : Behavior b) : Extends .cutoff t
  | done (v : Val) : Extends (.done v) (.done v)
  | transfer (site : Nat) (v : Val) : Extends (.transfer site v) (.transfer site v)
  | failed (msg : String) : Extends (.failed msg : Behavior b) (.failed msg)
  | ask (q : Request) (k k' : Reply q → Behavior b) (site : Option Nat)
      (later : ∀ r, Extends (k r) (k' r)) : Extends (.ask q k site) (.ask q k' site)
  | scope (site : Nat) (body : Extends p p') (after : ∀ v, Extends (k v) (k' v)) :
      Extends (.scope site p k) (.scope site p' k')

private theorem liftIO_extends {t u : Tree α} {f g : α → Behavior b}
    (h : Observation.Extends t u) (cont : ∀ x, Extends (f x) (g x)) :
    Extends (liftIO t f) (liftIO u g) := by
  induction h with
  | cutoff => exact .cutoff _
  | done v => exact cont v
  | failed msg => exact .failed msg
  | ask q k k' site _ ih => exact .ask q _ _ site ih

private theorem then_extends {x y : Behavior a} {f g : Val → Behavior b}
    (h : Extends x y) (cont : ∀ v, Extends (f v) (g v)) (ordinary : a = false) :
    Extends (thenDo x f ordinary) (thenDo y g ordinary) := by
  induction h with
  | cutoff => exact .cutoff _
  | done v => exact cont v
  | transfer => contradiction
  | failed msg => exact .failed msg
  | ask q _ _ site _ ih => exact .ask q _ _ site fun r => ih r ordinary
  | scope site child later _ ih => exact .scope site child (fun v => ih v ordinary)

private theorem apply_extends {r r' : Calls b} (hr : ∀ f vs, Extends (r f vs) (r' f vs))
    (f : Val) (vs : List Val) : Extends (applyValue r f vs) (applyValue r' f vs) := by
  cases f with
  | fnVal f => exact hr f vs
  | closed f v => exact apply_extends hr f (v :: vs)
  | _ => exact .failed _

mutual
private theorem value_extends {r r' : Calls false} (hr : ∀ f vs, Extends (r f vs) (r' f vs))
    (e : Expr) (env : Env) {k k' : Val → Behavior b} (hk : ∀ x, Extends (k x) (k' x)) :
    Extends (sourceValue r env e k) (sourceValue r' env e k') := by
  cases e with
  | lit v => exact hk v
  | fnVal f _ => exact hk (.fnVal f)
  | place i p => exact liftIO_extends (.refl _) hk
  | close f _ xs => exact args_extends hr xs env fun vs => hk (packClosure f vs)
  | block e => exact value_extends hr e env hk
  | pair a e =>
    exact value_extends hr a env fun x => value_extends hr e env fun y => hk (.pair x y)
  | dropThen a e => exact value_extends hr a env fun _ => value_extends hr e env hk
  | bind i _ a e => exact value_extends hr a env fun v => value_extends hr e ((i,v)::env) hk
  | branch c y n =>
    apply value_extends hr c env
    intro v
    cases v with
    | boolean f => cases f <;> first | exact value_extends hr y env hk | exact value_extends hr n env hk
    | _ => exact .failed _
  | host op site xs => exact args_extends hr xs env fun _ => liftIO_extends (.refl _) hk
  | scalar op xs => exact args_extends hr xs env fun _ => liftIO_extends (.refl _) hk
  | call f xs => exact args_extends hr xs env fun vs => then_extends (hr f vs) hk rfl
  | invoke f xs =>
    exact value_extends hr f env fun fnVal => args_extends hr xs env fun vs =>
      then_extends (apply_extends hr fnVal vs) hk rfl
private theorem args_extends {r r' : Calls false} (hr : ∀ f vs, Extends (r f vs) (r' f vs))
    (xs : Args) (env : Env) {k k' : List Val → Behavior b} (hk : ∀ vs, Extends (k vs) (k' vs)) :
    Extends (sourceArgs r env xs k) (sourceArgs r' env xs k') := by
  cases xs with
  | nil => exact hk []
  | cons e xs => exact value_extends hr e env fun x => args_extends hr xs env fun vs => hk (x :: vs)
end

private theorem eval_extends {r r' : Calls false} {k k' : Calls true}
    (hr : ∀ f xs, Extends (r f xs) (r' f xs)) (hk : ∀ f xs, Extends (k f xs) (k' f xs))
    (c : Code b) (env : Env) : Extends (eval r k env c) (eval r' k' env c) := by
  induction c generalizing env with
  | ret e => exact value_extends hr e env .done
  | resume site e => exact value_extends hr e env (.transfer site)
  | branch e yes no ih1 ih2 =>
    apply value_extends hr e env
    intro v
    cases v with
    | boolean b => cases b <;> first | exact ih1 env | exact ih2 env
    | _ => exact .failed _
  | bind id v rest ih1 ih2 => exact then_extends (ih1 env) (fun x => ih2 ((id,x)::env)) rfl
  | call name args => exact args_extends hr args env (hr name)
  | forward name args => exact args_extends hr args env (hk name)
  | fresh name args site caps tgt =>
    exact args_extends hr args env fun vs =>
      args_extends hr caps env fun saved =>
        .scope site (hk name vs) (fun v => hr tgt (saved ++ [v]))
  | forwardVia callee args =>
    exact value_extends hr callee env fun f => args_extends hr args env (apply_extends hk f)
  | freshVia callee args site caps tgt =>
    exact value_extends hr callee env fun f => args_extends hr args env fun vs =>
      args_extends hr caps env fun saved =>
        .scope site (apply_extends hk f vs) (fun v => hr tgt (saved ++ [v]))

private theorem source_extends (m : Module) {d d' : Dispatch} (hd : Observation.DispatchExtends d d')
    {n n' : Nat} (le : n ≤ n') (b : Bool) (f : String) (xs : List Val) :
    Extends (source m d n b f xs) (source m d' n' b f xs) := by
  induction n generalizing n' b f xs with
  | zero => exact .cutoff _
  | succ n ih =>
    cases n' with
    | zero => omega
    | succ n' =>
      have h := Nat.le_of_succ_le_succ le
      simp only [source]
      split
      next =>
        cases b with
        | false => exact liftIO_extends (hd f xs) .done
        | true => exact .failed _
      next decl hdecl =>
        split
        next => exact eval_extends (fun n vs => ih h false n vs) (fun n vs => ih h true n vs) _ _
        next => exact .failed _

private theorem observation_extends {t u : Behavior b} (h : Extends t u) (host : Handler σ)
    (slot : Slot b) (n : Nat) (s : σ) (control : ControlObserver σ) :
    let a := observe host t slot n s control
    let z := observe host u slot n s control
    a.events.IsPrefix z.events ∧ (a.result ≠ none → a = z) := by
  induction h generalizing n s with
  | cutoff => exact ⟨List.nil_prefix, fun bad => (bad rfl).elim⟩
  | done | transfer | failed => exact ⟨⟨[], by simp⟩, fun _ => rfl⟩
  | ask q k k' site _ ih =>
    cases hh : host q s with
    | mk reply state =>
      cases reply with
      | error e => simp [observe,hh]
      | ok x =>
        obtain ⟨hp,heq⟩ := ih x slot n state
        simp only [observe,hh]
        exact ⟨(List.prefix_cons_inj _).mpr hp, fun nz => congrArg _ (heq nz)⟩
  | @scope b p p' k k' site body after ihp ihk =>
    simp only [observe]
    split
    case isFalse => simp
    obtain ⟨hp,heq⟩ := ihp n (n+1) (control (.create n) s)
    generalize observe host p n (n+1) (control (.create n) s) control = a at hp heq ⊢
    generalize observe host p' n (n+1) (control (.create n) s) control = z at hp heq ⊢
    -- The right child may already have returned when the left child cut off.
    cases ha : a.result with
    | none =>
      simp only
      split <;> first
        | exact ⟨(List.prefix_cons_inj _).mpr (List.prefix_append_of_prefix hp), fun bad => (bad ha).elim⟩
        | exact ⟨(List.prefix_cons_inj _).mpr hp, fun bad => (bad ha).elim⟩
    | some result =>
      have eq := heq (by simp [ha])
      rw [← eq]
      cases result with
      | error msg => simp [ha]
      | ok x =>
        simp only [ha]
        have ⟨tail,done⟩ := ihk x slot a.nextId a.state
        exact ⟨(List.prefix_append_right_inj _).mpr tail, fun nz => congrArg _ (done nz)⟩

theorem stable_depth (m : Module) (name : String) (args : List Val) (host : Handler σ) (s : σ)
    {n n' : Nat} (le : n ≤ n') (control : ControlObserver σ := passive) :
    let a := report host (interpreted m n name args) s control
    let z := report host (interpreted m n' name args) s control
    a.events.IsPrefix z.events ∧ (a.result ≠ none → a = z) := by
  apply observation_extends
  apply source_extends _ _ le
  simpa [IOCEK.invoke_eq_source] using Observation.source_extends m.basis le

#print axioms apply_closure
#print axioms value_correct
#print axioms same_interactions
#print axioms callback_reports
#print axioms factory_session
#print axioms observed_reports_agree
#print axioms reports_agree
#print axioms indirect_forward
#print axioms at_most_once
#print axioms exactly_once
#print axioms stable_depth

end Risp.ContLinear
