import CompilerInvocation
import MachineFrames

/-! Operational refinement for mutually recursive, monomorphic unary word
functions. Rust function items and dynamically chosen function pointers use
numeric target labels; source dispatch independently resolves source names. -/
namespace Risp.Compiler.Calls
open Risp.Core (Ty Term Module Definition node)
open Risp.Machine (State Task Context Operand transition)
open Risp.Machine.Canonical (Path)

/-- Branching on the current argument can select a function pointer at run time. -/
inductive Pointer where
  | item (index : Nat)
  | choose (whenZero otherwise : Pointer)
  deriving Inhabited

inductive Expr where
  | arg | word (value : UInt32)
  | add (left right : Expr)
  | branch (test whenZero otherwise : Expr)
  | direct (index : Nat) (arg : Expr)
  | indirect (target : Pointer) (arg : Expr)
  deriving Inhabited

structure Proc where
  name : String
  binder : Nat
  mutable : Bool
  body : Expr
  deriving Inhabited
abbrev Program := List Proc

def nameAt (p : Program) (i : Nat) := (p[i]?.map Proc.name).getD ""
def Pointer.eval (x : UInt32) : Pointer → Nat
  | .item i => i
  | .choose yes no => if x == 0 then yes.eval x else no.eval x

/-- Target evaluation fuel bounds derivation depth, including recursion
through a computed function pointer. Siblings receive the same depth budget. -/
def eval (p : Program) : Nat → Expr → UInt32 → Option UInt32
  | 0,_,_ => none
  | depth+1,e,x => match e with
    | .arg => some x
    | .word n => some n
    | .add l r => return (← eval p depth l x) + (← eval p depth r x)
    | .branch c y n => do let v ← eval p depth c x; eval p depth (if v == 0 then y else n) x
    | .direct i a => do
      let v ← eval p depth a x
      let f ← p[i]?
      eval p depth f.body v
    | .indirect t a => do
      let v ← eval p depth a x
      let f ← p[t.eval x]?
      eval p depth f.body v

private def wordNode (op : Risp.Core.Op) (es : List Term) := node op (.value .word) es
private def readArg (id : Nat) := (Rust.variable .word id).core
private def zeroTest (e : Term) := node (.prim .isZero) (.value .bool) [e]
private def fnTy := Ty.fn [.word] .word

def Pointer.core (p : Program) (id : Nat) : Pointer → Term
  | .item i => node (.pointer (nameAt p i) []) (.value fnTy) []
  | .choose y n => node (.branch fnTy) (.value fnTy) [zeroTest (readArg id),y.core p id,n.core p id]

def Expr.core (p : Program) (id : Nat) : Expr → Term
  | .arg => readArg id
  | .word w => wordNode (.literal (.word w)) []
  | .add l r => wordNode (.prim .add) [l.core p id,r.core p id]
  | .branch c a b => wordNode (.branch .word) [zeroTest (c.core p id),a.core p id,b.core p id]
  | .direct i a => wordNode (.call (nameAt p i) []) [a.core p id]
  | .indirect t a => wordNode (.invoke [.word] .word) [t.core p id,a.core p id]

def Proc.formal (f : Proc) : Risp.Core.Formal := ⟨f.binder, if f.mutable then .mutOwner else .owned, .word⟩
def Proc.source (p : Program) (f : Proc) : Definition := ⟨f.name,⟨[],[f.formal],.word⟩,f.body.core p f.binder⟩

def Pointer.render : Pointer → StateM Nat String
  | .item i => do
    let t ← get
    set (t+1)
    return "{ let tmp" ++ toString t ++ ": fn(u32) -> u32 = g" ++ toString i ++ "; tmp" ++ toString t ++ " }"
  | .choose y n => do return "if (is_zero(x0)) { " ++ (← y.render) ++ " } else { " ++ (← n.render) ++ " }"

def Expr.render : Expr → StateM Nat String
  | .arg => return "x0"
  | .word w => return s!"{w}u32"
  | .add l r => do return "add32(" ++ (← l.render) ++ ", " ++ (← r.render) ++ ")"
  | .branch c y n => do return "if (is_zero(" ++ (← c.render) ++ ")) { " ++ (← y.render) ++ " } else { " ++ (← n.render) ++ " }"
  | .direct i a => do return "g" ++ toString i ++ "(" ++ (← a.render) ++ ")"
  | .indirect t a => do return "(" ++ (← t.render) ++ ")(" ++ (← a.render) ++ ")"

def render (p : Program) : String :=
  let emit : StateM Nat (List String) := (p.zipIdx.mergeSort (fun a b => a.1.name ≤ b.1.name)).mapM fun (f,i) => do
    return "\nfn g" ++ toString i ++ "(" ++ (if f.mutable then "mut " else "") ++
      "x0: u32) -> u32 {\n    " ++ (← f.body.render) ++ "\n}\n"
  prelude ++ String.join (emit.run' 0)

private def readPointer (names : List String) (id : Nat) : Nat → Term → Option Pointer
  | 0,_ => none
  | n+1,.node op _ forest => do
    match op,Risp.Machine.termsOf forest with
    | .pointer name [],[] => return .item (← names.zipIdx.lookup name)
    | .branch _,[test,y,b] =>
      guard (test = zeroTest (readArg id))
      return .choose (← readPointer names id n y) (← readPointer names id n b)
    | _,_ => none

private def readExpr (names : List String) (id : Nat) : Nat → Term → Option Expr
  | 0,_ => none
  | n+1,.node op _ forest => do
    let read := readExpr names id n
    match op,Risp.Machine.termsOf forest with
    | .owner place true,[] => guard (place = ⟨id,[]⟩); return .arg
    | .literal (.word w),[] => return .word w
    | .prim .add,[l,r] => return .add (← read l) (← read r)
    | .branch _,[.node (.prim .isZero) _ test,y,b] =>
      let [c] := Risp.Machine.termsOf test | none
      return .branch (← read c) (← read y) (← read b)
    | .call name [],[a] => return .direct (← names.zipIdx.lookup name) (← read a)
    | .invoke _ _,[ptr,a] => return .indirect (← readPointer names id n ptr) (← read a)
    | _,_ => none

private def readProc (names : List String) (f : Definition) : Option Proc := do
  let [arg] := f.sig.params | none
  return ⟨f.label,arg.id,arg.mode == .mutOwner,← readExpr names arg.id (height f.body) f.body⟩

deriving instance DecidableEq for Risp.Core.Formal, Risp.Core.Sig, Definition

structure Linked (m : Module) (p : Program) : Prop where
  lookup : ∀ i : Fin p.length, m.defs.find? (·.label == p[i].name) = some (p[i].source p)
  image : m.defs = p.map (Proc.source p)

def recover (m : Module) : Option {p : Program // Linked m p} := do
  guard m.views.isEmpty
  let p ← m.defs.mapM (readProc (m.defs.map Definition.label))
  if h : (∀ i : Fin p.length, m.defs.find? (·.label == p[i].name) = some (p[i].source p)) ∧
      m.defs = p.map (Proc.source p) then return ⟨p,h.1,h.2⟩ else none

private def fr (s : State) (todo : List Task) (vs : List Operand) := {s with work := todo,operands := vs}
private def bump (s : State) (n : Nat) := {s with nextRoot := s.nextRoot+n,nextActivation := s.nextActivation+n}
private def parameter (s : State) (x : UInt32) :=
  {s with store := (s.nextRoot,.value (.word x))::s.store,nextRoot := s.nextRoot+1,nextActivation := s.nextActivation+1}
private def ctxAt (s : State) (id : Nat) : Context := ⟨[(id,.owner s.nextRoot)],[],s.nextActivation⟩
private def Bounded (s : State) := ∀ row ∈ s.store, row.1 < s.nextRoot
private def Readable (s : State) (ctx : Context) (id : Nat) (x : UInt32) :=
  ∃ r, ctx.locals.lookup id = some (.owner r) ∧ s.store.lookup r = some (.value (.word x))
private def wordOp (x : UInt32) := Operand.value (.word x)
private def ptrOp (p : Program) (i : Nat) := Operand.value (.function ⟨nameAt p i,[]⟩)

private theorem join (h : Path m s t) (g : Path m t u) : Path m s u := by
  induction h with | refl => exact g | next a _ ih => exact .next a (ih g)
private theorem bump_bump (s : State) (n k : Nat) : bump (bump s n) k = bump s (n+k) := by
  simp [bump,Nat.add_assoc]
private theorem bump_ok (ok : Bounded s) (k : Nat) : Bounded (bump s k) := fun row mem =>
  Nat.lt_of_lt_of_le (ok row mem) (Nat.le_add_right ..)
private theorem parameter_ok (ok : Bounded s) (x : UInt32) : Bounded (parameter s x) := by
  intro row inside
  rcases List.mem_cons.mp inside with rfl | older
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (ok row older)
private theorem parameter_readable (s : State) (id : Nat) (x : UInt32) :
    Readable (parameter s x) (ctxAt s id) id x := ⟨s.nextRoot,by simp [ctxAt],by simp [parameter]⟩

private def environment (x : UInt32) : Valuation
  | .word,_ => x | .bit,_ => false | .symbol,_ => "" | .unit,_ => ()

private theorem read (m : Module) (ctx : Context) (s : State) (id : Nat) (x : UInt32)
    (ok : Readable s ctx id x) (tail : List Task) (vs : List Operand) :
    Path m (fr s (.eval ctx (readArg id)::tail) vs) (fr s tail (wordOp x::vs)) :=
  expression_simulation m ctx s (environment x) (.variable .word id) ok tail vs

private theorem choosePath (m : Module) (s : State) (ctx : Context) (y n : Term) (b : Bool) (tail : List Task) (vs : List Operand) :
    Path m (fr s (.choose ctx y n :: tail) (.value (.boolean b)::vs))
      (fr s (.eval ctx (if b then y else n)::tail) vs) := by
  cases b <;> exact .next rfl (.next rfl .refl)

private theorem pointerPath (m : Module) (p : Program) (s : State) (ctx : Context) (id : Nat) (x : UInt32)
    (ready : Readable s ctx id x) (t : Pointer) (tail : List Task) (vs : List Operand) :
    Path m (fr s (.eval ctx (t.core p id)::tail) vs) (fr s tail (ptrOp p (t.eval x)::vs)) := by
  induction t with
  | item i => exact .next rfl .refl
  | choose y n iy ino =>
    have cond := expression_simulation m ctx s (environment x) (.isZero (.variable .word id)) ready
      (.choose ctx (y.core p id) (n.core p id)::tail) vs
    apply Path.next rfl
    apply Path.next rfl
    apply join cond
    apply join (choosePath m s ctx _ _ (x == 0) tail vs)
    cases h : x == 0 <;> simp [Pointer.eval,h,iy,ino]

private theorem source_lookup (linked : Linked m p) (atIndex : p[i]? = some f) :
    m.defs.find? (·.label == nameAt p i) = some (f.source p) := by
  have inside : i < p.length := List.getElem?_eq_some_iff.mp atIndex |>.1
  have value : p[i] = f := by simpa [inside] using atIndex
  simpa [nameAt,atIndex,value] using linked.lookup ⟨i,inside⟩

private theorem enter (m : Module) (p : Program) (linked : Linked m p) (s : State) (i : Nat) (f : Proc)
    (found : p[i]? = some f) (direct : Bool) (x : UInt32) (tail : List Task) (vs : List Operand) :
    let label : Risp.CallMachine.Label := ⟨nameAt p i,[]⟩
    let target := if direct then some label else none
    let stack := if direct then vs else ptrOp p i::vs
    Path m (fr s (.dispatch target 1::tail) (wordOp x::stack))
      (fr (parameter s x) (.eval (ctxAt s f.binder) (f.body.core p f.binder) :: .leave [s.nextRoot]::tail) vs) := by
  dsimp only
  have lookup := source_lookup linked found
  cases direct
  · exact .next (Risp.Machine.dispatch_indirect (actuals := [wordOp x]) rfl rfl lookup rfl rfl) (.next rfl .refl)
  · exact .next (Risp.Machine.dispatch_direct (actuals := [wordOp x]) rfl rfl lookup rfl rfl) (.next rfl .refl)

private theorem leave (m : Module) (s : State) (bounded : Bounded s) (x out : UInt32) (n : Nat)
    (tail : List Task) (vs : List Operand) :
    Path m (fr (bump (parameter s x) n) (.leave [s.nextRoot]::tail) (wordOp out::vs))
      (fr (bump s (1+n)) tail (wordOp out::vs)) := by
  have filter : Risp.Machine.withoutRoot s.nextRoot s.store = s.store := by
    apply List.filter_eq_self.mpr
    intro row mem
    exact bne_iff_ne.mpr (Nat.ne_of_lt (bounded row mem))
  let middle := fr (bump s (1+n)) (.clean [.copy]::tail) (wordOp out::vs)
  apply Path.next (t:=middle)
  · simp [fr,middle,bump,parameter,transition,Risp.Machine.perform,Risp.Machine.detachRoots,
      Risp.Machine.withoutRoot] at filter ⊢
    simp [pure,Except.pure,Nat.add_assoc,Risp.OwnedStore.tokens,Risp.OwnedStore.valueTree]
    exact filter
  · exact .next rfl (.next rfl .refl)

private def Sim (m : Module) (p : Program) (e : Expr) (x out : UInt32) : Prop :=
  ∀ s ctx id, Bounded s → Readable s ctx id x → ∀ tail vs, ∃ n,
    Path m (fr s (.eval ctx (e.core p id)::tail) vs) (fr (bump s n) tail (wordOp out::vs))

private theorem callResult (linked : Linked m p) (found : p[i]? = some f) (body : Sim m p f.body v out)
    (s : State) (bounded : Bounded s) (direct : Bool) (tail : List Task) (vs : List Operand) :
    ∃ n, Path m (fr s (.dispatch (if direct then some ⟨nameAt p i,[]⟩ else none) 1::tail)
      (wordOp v :: (if direct then vs else ptrOp p i::vs))) (fr (bump s n) tail (wordOp out::vs)) := by
  obtain ⟨n,run⟩ := body (parameter s v) (ctxAt s f.binder) f.binder (parameter_ok bounded v)
    (parameter_readable s f.binder v) (.leave [s.nextRoot]::tail) vs
  exact ⟨1+n,join (enter m p linked s i f found direct v tail vs) (join run (leave m s bounded v out n tail vs))⟩

private theorem directResult (linked : Linked m p) (arg : Sim m p a x v)
    (found : p[i]? = some f) (body : Sim m p f.body v out) : Sim m p (.direct i a) x out := by
  intro s ctx id bounded ready tail vs
  obtain ⟨l,left⟩ := arg s ctx id bounded ready (.dispatch (some ⟨nameAt p i,[]⟩) 1::tail) vs
  obtain ⟨r,right⟩ := callResult linked found body (bump s l) (bump_ok bounded l) true tail vs
  refine ⟨l+r,.next rfl (.next rfl (join left ?_))⟩
  simpa [bump_bump] using right

private theorem indirectResult (linked : Linked m p) (t : Pointer) (arg : Sim m p a x v)
    (found : p[t.eval x]? = some f) (body : Sim m p f.body v out) : Sim m p (.indirect t a) x out := by
  intro s ctx id bounded ready tail vs
  obtain ⟨l,left⟩ := arg s ctx id bounded ready (.dispatch none 1::tail) (ptrOp p (t.eval x)::vs)
  obtain ⟨r,right⟩ := callResult linked found body (bump s l) (bump_ok bounded l) false tail vs
  refine ⟨l+r,.next rfl (.next rfl (join (pointerPath m p s ctx id x ready t _ vs) (.next rfl (join left ?_))))⟩
  simpa [bump_bump] using right

private theorem addResult (left : Sim m p l x a) (right : Sim m p r x b) : Sim m p (.add l r) x (a+b) := by
  intro s ctx id bounded ready tail vs
  obtain ⟨i,hl⟩ := left s ctx id bounded ready (.charge (.eval ctx (r.core p id))::.primitive .add::tail) vs
  obtain ⟨j,hr⟩ := right (bump s i) ctx id (bump_ok bounded i) ready (.primitive .add::tail) (wordOp a::vs)
  refine ⟨i+j,.next rfl (.next rfl (join hl (.next rfl (join hr ?_))))⟩
  rw [bump_bump]
  exact .next rfl .refl

private theorem branchResult (cond : Sim m p c x v) (arm : Sim m p (if v == 0 then y else n) x out) :
    Sim m p (.branch c y n) x out := by
  intro s ctx id bounded ready tail vs
  obtain ⟨i,hc⟩ := cond s ctx id bounded ready (.primitive .isZero::.choose ctx (y.core p id) (n.core p id)::tail) vs
  obtain ⟨j,ha⟩ := arm (bump s i) ctx id (bump_ok bounded i) ready tail vs
  refine ⟨i+j,.next rfl (.next rfl (.next rfl (.next rfl (join hc (.next rfl (join (choosePath m (bump s i) ctx (y.core p id) (n.core p id) (v == 0) tail vs) ?_))))))⟩
  cases h : v == 0 <;> simpa only [h,Bool.false_eq_true,if_false,if_true,bump_bump] using ha

private theorem eval_sim (linked : Linked m p) (success : eval p depth e x = some out) : Sim m p e x out := by
  induction depth generalizing e x out with
  | zero => contradiction
  | succ depth ih =>
    cases e with
    | arg =>
      simp [eval] at success; subst out
      exact fun s ctx id _ ready tail vs => ⟨0,read m ctx s id x ready tail vs⟩
    | word v =>
      simp [eval] at success; subst out
      exact fun _ _ _ _ _ _ _ => ⟨0,.next rfl .refl⟩
    | add l r =>
      simp only [eval,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at success
      obtain ⟨v,lok,w,rok,rfl⟩ := success
      exact addResult (ih lok) (ih rok)
    | branch c y n =>
      obtain ⟨v,ok,test⟩ := Option.bind_eq_some_iff.mp success
      exact branchResult (ih ok) (ih test)
    | direct i a =>
      obtain ⟨v,ok,rest⟩ := Option.bind_eq_some_iff.mp success
      obtain ⟨f,found,run⟩ := Option.bind_eq_some_iff.mp rest
      exact directResult linked (ih ok) found (ih run)
    | indirect t a =>
      obtain ⟨v,ok,rest⟩ := Option.bind_eq_some_iff.mp success
      obtain ⟨f,found,run⟩ := Option.bind_eq_some_iff.mp rest
      exact indirectResult linked t (ih ok) found (ih run)

private def base : State := {nextActivation := 0}
private def start (name : String) (x : UInt32) : State :=
  fr (parameter base x) [.charge .hostActual,.dispatch (some ⟨name,[]⟩) 1,.leave [0]] [wordOp x]
private theorem launched {i : Nat} {f : Proc} (linked : Linked m p) (found : p[i]? = some f)
    (visible : Risp.LastUse.Front.identifier f.name = true) (x : UInt32) :
    Risp.Machine.initial m ⟨f.name,[]⟩ [.word x] = .ok (start f.name x) := by
  have key : nameAt p i = f.name := by simp [nameAt,found]
  have fn := source_lookup linked found
  rw [key] at fn
  have exported : f.name ∈ (m.defs.map Definition.label).filter Risp.LastUse.Front.identifier :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_of_find?_eq_some fn),visible⟩
  have sig : (Risp.CallMachine.Label.mk f.name []).signature m.program.globals = some (f.source p).sig := by
    simp [Risp.CallMachine.Label.signature,Risp.Core.Module.program,fn,Proc.source,Proc.formal,
      Risp.Core.Sig.instantiate,Risp.Core.Ty.subst,guard]
  simp only [Risp.Machine.initial,Risp.Host.decodeRequest,exported,sig]
  cases mode : f.mutable <;>
    simp [Proc.source,Proc.formal,mode,guard,Risp.Host.portable,Risp.Host.decodeArgs,
      Risp.Host.Input.valid,Risp.Host.Input.type,Risp.Host.pass,Risp.Host.materialize,Risp.Core.Ty.copyable,
      Risp.Host.width,Risp.Host.Input.size,Risp.Machine.hostBacking,Risp.Machine.hostOperand,
      Risp.OwnedStore.pack,start,base,parameter,fr,wordOp,bind,pure,Except.pure]

private theorem more (m : Module) (s : State) (n : Nat) (ok : Risp.Machine.run m n s = .ok v) :
    ∀ k ≥ n, Risp.Machine.run m k s = .ok v := by
  intro k le
  induction le with
  | refl => exact ok
  | step _ ih => exact Risp.Compiler.Invocation.more_steps m _ ih

/-- Every successful finite target evaluation of a linked function, including
recursive and indirect calls, agrees with the real source host driver. Both
stores have been unwound and all sufficient source budgets return the word. -/
theorem public_call {i : Nat} {f : Proc} (linked : Linked m p) (found : p[i]? = some f)
    (visible : Risp.LastUse.Front.identifier f.name = true) (computed : eval p depth f.body x = some out) :
    ∃ first last steps, Risp.Machine.initial m ⟨f.name,[]⟩ [.word x] = .ok first ∧
      Path m first last ∧ last.store = [] ∧ Risp.Machine.returned last = some (.word out) ∧
      ∀ fuel ≥ steps, nativeObservation m ⟨f.name,[]⟩ [.word x] fuel =
        .ok (Risp.Core.Driver.render (.word out) ++ "\n") := by
  have init := launched linked found visible x
  have bound : Bounded base := by intro row h; contradiction
  obtain ⟨n,call⟩ := callResult linked found (eval_sim linked computed) (parameter base x)
    (parameter_ok bound x) true [.leave [0]] []
  have key : nameAt p i = f.name := by simp [nameAt,found]
  simp only [key,if_true] at call
  let stop := fr (bump base (1+n)) [] [wordOp out]
  have all : Path m (start f.name x) stop :=
    .next rfl (.next rfl (join call (leave m base bound x out n [] [])))
  have ret : Risp.Machine.returned stop = some (.word out) := rfl
  obtain ⟨steps,run⟩ := Risp.Machine.Canonical.run_of_path all ret
  refine ⟨_,_,steps,init,all,rfl,ret,?_⟩
  intro fuel enough
  simp [nativeObservation,init,more m _ _ run fuel enough,Risp.Host.encode,pure,bind,Except.bind,Except.pure]

/-- Whole translation-unit checking also pins the numeric labels, temporary
names, parameter declarations, function bodies, and primitive helper text. -/
def predict (m : Module) (rust name : String) (x : UInt32) (depth : Nat) : Except String String := do
  let some cert := recover m | throw "outside the verified unary call grammar"
  unless render cert.val == rust do throw "emitted Rust module differs from the verified translation"
  let i := (cert.val.map Proc.name).idxOf name
  let some f := cert.val[i]? | throw "InterfaceError: unknown function"
  unless f.name == name && Risp.LastUse.Front.identifier f.name do throw "InterfaceError: private name"
  let some out := eval cert.val depth f.body x | throw "Limit(target-depth)"
  return Risp.Core.Driver.render (.word out) ++ "\n"

theorem predict_sound (ok : predict m rust name x depth = .ok stdout) :
    ∃ p, Linked m p ∧ rust = render p ∧ ∃ cost, ∀ fuel ≥ cost,
      nativeObservation m ⟨name,[]⟩ [.word x] fuel = .ok stdout := by
  unfold predict at ok
  cases hc : recover m with
  | none => simp [hc,throw] at ok
  | some cert =>
    by_cases bytes : render cert.val = rust
    · let idx := (cert.val.map Proc.name).idxOf name
      cases hit : cert.val[idx]? with
      | none =>
        change cert.val[(cert.val.map Proc.name).idxOf name]? = none at hit
        simp [hc,bytes,hit,throw] at ok
      | some f =>
        change cert.val[(cert.val.map Proc.name).idxOf name]? = some f at hit
        by_cases visible : f.name = name ∧ Risp.LastUse.Front.identifier f.name = true
        · obtain ⟨rfl,idOK⟩ := visible
          cases hv : eval cert.val depth f.body x with
          | none => simp [hc,bytes,hit,idOK,hv,throw] at ok
          | some out =>
            simp [hc,bytes,hit,idOK,hv,pure,Except.pure] at ok
            obtain ⟨_,_,cost,_,_,_,_,runs⟩ := public_call cert.property hit idOK hv
            exact ⟨cert.val,cert.property,bytes.symm,cost,ok ▸ runs⟩
        · simp [hc,bytes,hit,visible,throw,pure,Except.pure,bind,Except.bind] at ok
    · simp [hc,bytes,throw,pure,Except.pure,bind,Except.bind] at ok

/-- A genuine recursive cycle does not produce a target result at any finite
depth. The target evaluator makes no global acyclicity or termination assumption. -/
theorem self_cycle {i : Nat} (found : p[i]? = some f) (self : f.body = .direct i .arg) :
    ∀ depth x, eval p depth f.body x = none := by
  intro depth
  induction depth with
  | zero => intro; rfl
  | succ depth ih =>
    intro x
    rw [self,eval]
    cases depth with
    | zero => rfl
    | succ n => simpa [eval,found] using ih x

private theorem active_of_step (step : transition m s = .ok t) : Risp.Machine.returned s = none := by
  cases hs : s.work with
  | nil => simp [transition,hs,throw] at step
  | cons => simp [Risp.Machine.returned,hs]

private theorem limit_prefix (prefix_ : Path m s t)
    (limit : ∀ k ≤ budget, Risp.Machine.run m k t = .error "Limit(runtime)") :
    Risp.Machine.run m budget s = .error "Limit(runtime)" := by
  induction prefix_ generalizing budget with
  | refl => exact limit _ (by omega)
  | next step tail ih =>
    have active := active_of_step step
    cases budget with
    | zero => simp [Risp.Machine.run,active]
    | succ k =>
      simp only [Risp.Machine.run,active,Risp.Machine.step,StateT.run,bind,Except.bind,step,pure,Except.pure]
      exact ih (fun j h => limit j (by omega))

private theorem spinning {i : Nat} {f : Proc} (linked : Linked m p)
    (found : p[i]? = some f) (self : f.body = .direct i .arg) :
    ∀ budget s ctx id x, Readable s ctx id x → ∀ tail vs,
      Risp.Machine.run m budget (fr s (.eval ctx ((Expr.direct i .arg).core p id)::tail) vs) =
        .error "Limit(runtime)" := by
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro s ctx id x ready tail vs
    let charge := fr s (.charge (.eval ctx (readArg id))::.dispatch (some ⟨nameAt p i,[]⟩) 1::tail) vs
    have first : transition m (fr s (.eval ctx ((Expr.direct i .arg).core p id)::tail) vs) = .ok charge := rfl
    have rest := enter m p linked s i f found true x tail vs
    rw [self] at rest
    have prefix_ : Path m charge (fr (parameter s x) (.eval (ctxAt s f.binder) ((Expr.direct i .arg).core p f.binder)::
        .leave [s.nextRoot]::tail) vs) := .next rfl (join (read m ctx s id x ready _ vs) rest)
    cases budget with
    | zero => rfl
    | succ k =>
      simp only [Risp.Machine.run,active_of_step first,Risp.Machine.step,StateT.run,bind,Except.bind,first,pure,Except.pure]
      exact limit_prefix prefix_ (fun j bound => ih j (by omega) _ _ _ _ (parameter_readable s f.binder x) _ _)

/-- At an unconditional self call both models exhaust every finite budget.
Each recursive round allocates a fresh activation and forwards its argument. -/
theorem cycle_correspondence {i : Nat} {f : Proc} (linked : Linked m p) (found : p[i]? = some f)
    (self : f.body = .direct i .arg) (visible : Risp.LastUse.Front.identifier f.name = true) (x : UInt32) :
    (∀ depth, eval p depth f.body x = none) ∧
    ∀ fuel, nativeObservation m ⟨f.name,[]⟩ [.word x] fuel = .error "Limit(runtime)" := by
  refine ⟨fun depth => self_cycle found self depth x,?_⟩
  intro budget
  have init := launched linked found visible x
  have arrival := enter m p linked (parameter base x) i f found true x [.leave [0]] []
  have name : nameAt p i = f.name := by simp [nameAt,found]
  rw [self] at arrival
  simp only [name,if_true] at arrival
  have prefix_ : Path m (start f.name x) _ := .next rfl (.next rfl arrival)
  have exhausted := limit_prefix (budget:=budget) prefix_ (fun k _ => spinning linked found self k _ _ _ _
    (parameter_readable (parameter base x) f.binder x) _ _)
  simp [nativeObservation,init,exhausted,bind,Except.bind]

#print axioms cycle_correspondence
#print axioms public_call
#print axioms predict_sound
#print axioms self_cycle
end Risp.Compiler.Calls
