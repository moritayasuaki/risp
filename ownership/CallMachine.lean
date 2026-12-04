import CoreTypes
import CoreReader
import FlowSafety
import Stdlib

namespace Risp.CallMachine

open Risp.Core
open Risp.Flow (Place)
open Risp.Stdlib (Datum)

structure Label where
  name : String
  args : List Ty
  deriving Repr, DecidableEq

def Label.signature (l : Label) (globals : Globals) : Option Sig := do
  let s ← globals l.name
  s.instantiate [] l.args

inductive Port where
  | owned (t : Ty) | shared (t : Ty)
  deriving Repr, DecidableEq

def Formal.port (f : Risp.Core.Formal) : Port :=
  if f.mode = .shared then .shared f.ty else .owned f.ty

def Sig.inputs (s : Sig) : List Port := (s.params.map Formal.port).reverse

inductive Value where
  | unit | boolean (b : Bool) | word (n : UInt32) | symbol (s : String)
  | datum (d : Datum) | pair (left right : Value) | function (key : Label)
  deriving Repr

abbrev validSymbol := Risp.LastUse.Front.validSymbol

def datumValid : Datum → Bool
  | .sym _ s => validSymbol s
  | .cons _ l r => datumValid l && datumValid r
  | _ => true

inductive Typed (globals : Globals) : Value → Ty → Prop where
  | unit : Typed globals .unit .unit
  | boolean : Typed globals (.boolean b) .bool
  | word : Typed globals (.word n) .word
  | symbol (spelling : validSymbol s = true) : Typed globals (.symbol s) .symbol
  | datum (spelling : datumValid d = true) : Typed globals (.datum d) .datum
  | pair : Typed globals a x → Typed globals b y → Typed globals (.pair a b) (.pair x y)
  | function : key.signature globals = some sig → (∀ p ∈ sig.params, p.mode ≠ .shared) →
      Typed globals (.function key) (.fn (sig.params.map (·.ty)) sig.result)

/-- Only direct-call operands can hold a descriptor. A function value never
contains a local environment, shared argument or pinned caller capability. -/
inductive Arg where
  | val (v : Value)
  | ref (target : Place)
  deriving Repr

abbrev Heap := Place → Option Value
abbrev Layout := Place → Option Ty

inductive Fits (globals : Globals) (layout : Layout) : Arg → Port → Prop where
  | val : Typed globals v t → Fits globals layout (.val v) (.owned t)
  | ref : layout a = some t → Fits globals layout (.ref a) (.shared t)

inductive Stack (globals : Globals) (layout : Layout) : List Arg → List Port → Prop where
  | nil : Stack globals layout [] []
  | cons : Fits globals layout x t → Stack globals layout xs ts →
      Stack globals layout (x::xs) (t::ts)

private theorem splitStack (ok : Stack g l vs (args ++ rest)) :
    ∃ actuals waiting, vs = actuals ++ waiting ∧ Stack g l actuals args ∧
      Stack g l waiting rest ∧ actuals.length = args.length := by
  induction args generalizing vs with
  | nil => exact ⟨[],vs,rfl,.nil,ok,rfl⟩
  | cons t ts ih =>
    cases ok with
    | cons fits tail =>
      obtain ⟨xs,ys,rfl,hxs,hys,len⟩ := ih tail
      exact ⟨_::xs,ys,rfl,.cons fits hxs,hys,by simp [len]⟩

private theorem getSlot {n : Nat} (ok : Stack g l vs ts) (atType : ts[n]? = some ty) :
    ∃ v, vs[n]? = some v ∧ Fits g l v ty := by
  induction ok generalizing n with
  | nil => simp at atType
  | cons head tail ih =>
    cases n with
    | zero => simp at atType; cases atType; exact ⟨_,rfl,head⟩
    | succ n => exact ih (by simpa using atType)

private theorem eraseSlot (ok : Stack g l vs ts) (n : Nat) :
    Stack g l (vs.eraseIdx n) (ts.eraseIdx n) := by
  induction ok generalizing n with
  | nil => exact .nil
  | cons head tail ih =>
    cases n with
    | zero => exact tail
    | succ n => exact .cons head (ih n)

inductive Code where
  | ret
  | literal (v : Value) (next : Code)
  | copy (index : Nat) (next : Code)
  | move (index : Nat) (next : Code)
  | drop (next : Code)
  | share (target : Place) (next : Code)
  | load (next : Code)
  | add (next : Code)
  | pair (next : Code)
  | choose (yes no : Code)
  | call (label : Label) (next : Code)
  | invoke (arity : Nat) (next : Code)
  deriving Repr

structure Module where
  globals : Globals
  body : Label → Option Code
  layout : Layout

def canCopy : Port → Bool
  | .owned t => t.copyable []
  | .shared _ => true  -- forwarding an already shared prepared operand

/-- Extrinsic stack typing allows ill-typed opcodes to exist. A callee starts
with its prepared actuals. Its caller retains all suspended earlier operands. -/
inductive Checks (m : Module) (result : Ty) : Code → List Port → Prop where
  | ret : Checks m result .ret (.owned result :: rest)
  | literal : Typed m.globals v t → Checks m result k (.owned t :: ts) →
      Checks m result (.literal v k) ts
  | copy : ts[n]? = some t → canCopy t = true → Checks m result k (t::ts) →
      Checks m result (.copy n k) ts
  | move : ts[n]? = some t → Checks m result k (t::ts.eraseIdx n) →
      Checks m result (.move n k) ts
  | drop : Checks m result k ts → Checks m result (.drop k) (t::ts)
  | share : m.layout a = some t → Checks m result k (.shared t :: ts) →
      Checks m result (.share a k) ts
  | load : t.copyable [] = true → Checks m result k (.owned t :: ts) →
      Checks m result (.load k) (.shared t :: ts)
  | add : Checks m result k (.owned .word :: ts) →
      Checks m result (.add k) (.owned .word :: .owned .word :: ts)
  | pair : Checks m result k (.owned (.pair l r) :: ts) →
      Checks m result (.pair k) (.owned r :: .owned l :: ts)
  | choose : Checks m result a ts → Checks m result b ts →
      Checks m result (.choose a b) (.owned .bool :: ts)
  | call : f.signature m.globals = some sig → Checks m result k (.owned sig.result :: ts) →
      Checks m result (.call f k) (Sig.inputs sig ++ ts)
  | invoke : Checks m result k (.owned out :: ts) →
      Checks m result (.invoke args.length k)
        (args.reverse.map Port.owned ++ .owned (.fn args out) :: ts)

/-- Type synthesis of values inspects the actual code table for a function
pointer, including its generic bounds and all its parameter modes. -/
def valueType (g : Globals) : (v : Value) → Option ((t : Ty) × PLift (Typed g v t))
  | .unit => some ⟨_,⟨.unit⟩⟩
  | .word _ => some ⟨_,⟨.word⟩⟩
  | .boolean _ => some ⟨_,⟨.boolean⟩⟩
  | .symbol s => if h : validSymbol s then some ⟨_,⟨.symbol h⟩⟩ else none
  | .datum d => if h : datumValid d then some ⟨_,⟨.datum h⟩⟩ else none
  | .pair a b => do
    let ⟨_,⟨x⟩⟩ ← valueType g a
    let ⟨_,⟨y⟩⟩ ← valueType g b
    return ⟨_,⟨.pair x y⟩⟩
  | .function key => do
    match h : key.signature g with
    | none => none
    | some s =>
      if good : ∀ p ∈ s.params, p.mode ≠ .shared then
        return ⟨_,⟨.function h good⟩⟩
      else none

/-- Recheck a ground control body without executing its function calls. The
returned derivation certifies the full stack contract at every reachable opcode. -/
def checkCode (m : Module) (r : Ty) : (code : Code) → (ts : List Port) →
    Option (PLift (Checks m r code ts))
  | .ret, .owned t :: _ =>
    if h : r = t then some ⟨h ▸ Checks.ret⟩ else none
  | .literal v k, ts => do
    let ⟨t,⟨value⟩⟩ ← valueType m.globals v
    return ⟨.literal value (← checkCode m r k (.owned t :: ts)).down⟩
  | .copy n k, ts => do
    match atSlot : ts[n]? with
    | none => none
    | some t =>
      if allowed : canCopy t then
        return ⟨.copy atSlot allowed (← checkCode m r k (t::ts)).down⟩
      else none
  | .move n k, ts => do
    match atSlot : ts[n]? with
    | none => none
    | some t => return ⟨.move atSlot (← checkCode m r k (t::ts.eraseIdx n)).down⟩
  | .drop k, _ :: ts => do return ⟨.drop (← checkCode m r k ts).down⟩
  | .share a k, ts => do
    match h : m.layout a with
    | none => none
    | some t => return ⟨.share h (← checkCode m r k (.shared t::ts)).down⟩
  | .load k, .shared t :: ts => do
    if h : t.copyable [] then return ⟨.load h (← checkCode m r k (.owned t::ts)).down⟩
    else none
  | .add k, .owned .word :: .owned .word :: ts => do
    return ⟨.add (← checkCode m r k (.owned .word::ts)).down⟩
  | .pair k, .owned b :: .owned a :: ts => do
    return ⟨.pair (← checkCode m r k (.owned (.pair a b)::ts)).down⟩
  | .choose a b, .owned .bool :: ts => do
    return ⟨.choose (← checkCode m r a ts).down (← checkCode m r b ts).down⟩
  | .call key k, ts => do
    match h : key.signature m.globals with
    | none => none
    | some s =>
      let rest := ts.drop s.params.length
      if shape : ts = Sig.inputs s ++ rest then
        return ⟨shape ▸ Checks.call h (← checkCode m r k (.owned s.result :: rest)).down⟩
      else none
  | .invoke n k, ts => do
    let .owned (.function ps out) :: rest := ts.drop n | none
    let args := ps.toList
    if len : n = args.length then
      if shape : ts = args.reverse.map Port.owned ++ .owned (.fn args out) :: rest then
        return ⟨len ▸ shape ▸ Checks.invoke (← checkCode m r k (.owned out::rest)).down⟩
      else none
    else none
  | _, _ => none

def BodyTyping (m : Module) : Prop := ∀ key sig, key.signature m.globals = some sig →
  ∃ body, m.body key = some body ∧ Checks m sig.result body (Sig.inputs sig)

def HeapTyping (m : Module) (heap : Heap) : Prop :=
  ∀ a t, m.layout a = some t → ∃ v, heap a = some v ∧ Typed m.globals v t

def pins : List Arg → List Place
  | [] => []
  | .ref a :: xs => a :: pins xs
  | .val _ :: xs => pins xs

structure Frame where
  rest : Code
  waiting : List Arg
  pinned : List Place
  deriving Repr

inductive Config where
  | active (code : Code) (operands : List Arg) (frames : List Frame)
  | final (v : Value)
  deriving Repr

/-- The control driver is independent of Checks. It can fault on bad stack slots,
missing bodies, missing referents, a non-function callee or the wrong primitive tag. -/
def drive (m : Module) (heap : Heap) : Config → Option Config
  | .final _ => none
  | .active code vs frames => do
    match code with
    | .ret =>
      let .val v :: _ := vs | none
      match frames with
      | [] => return .final v
      | f :: callers => return .active f.rest (.val v :: f.waiting) callers
    | .literal v k => return .active k (.val v :: vs) frames
    | .copy n k => return .active k ((← vs[n]?) :: vs) frames
    | .move n k => return .active k ((← vs[n]?) :: vs.eraseIdx n) frames
    | .drop k =>
      let _ :: tail := vs | none
      return .active k tail frames
    | .share a k =>
      let _ ← heap a
      return .active k (.ref a :: vs) frames
    | .load k =>
      let .ref a :: rest := vs | none
      return .active k (.val (← heap a) :: rest) frames
    | .add k =>
      let .val (.word b) :: .val (.word a) :: rest := vs | none
      return .active k (.val (.word (a+b)) :: rest) frames
    | .pair k =>
      let .val b :: .val a :: rest := vs | none
      return .active k (.val (.pair a b) :: rest) frames
    | .choose a b =>
      let .val (.boolean test) :: rest := vs | none
      return .active (if test then a else b) rest frames
    | .call label k =>
      let sig ← label.signature m.globals
      let body ← m.body label
      let argc := sig.params.length
      guard (argc ≤ vs.length)
      let actuals := vs.take argc
      return .active body actuals (⟨k,vs.drop argc,pins actuals⟩ :: frames)
    | .invoke argc k =>
      let .val (.function f) :: rest := vs.drop argc | none
      let body ← m.body f
      return .active body (vs.take argc) (⟨k,rest,[]⟩ :: frames)

def PinsValid (heap : Heap) (ps : List Place) := ∀ a ∈ ps, ∃ v, heap a = some v

inductive ReturnsTo (m : Module) (heap : Heap) (finalTy : Ty) : List Frame → Ty → Prop where
  | halt : ReturnsTo m heap finalTy [] finalTy
  | resume : Stack m.globals m.layout vs ts → Checks m callerResult k (.owned innerResult :: ts) →
      PinsValid heap ps → ReturnsTo m heap finalTy frames callerResult →
      ReturnsTo m heap finalTy (⟨k,vs,ps⟩ :: frames) innerResult

inductive Good (m : Module) (heap : Heap) (finalTy : Ty) : Config → Prop where
  | final : Typed m.globals v finalTy → Good m heap finalTy (.final v)
  | active : Checks m result code ts → Stack m.globals m.layout vs ts →
      ReturnsTo m heap finalTy frames result → Good m heap finalTy (.active code vs frames)

private theorem pins_valid (heapOK : HeapTyping m heap) (ok : Stack m.globals m.layout vs ts) :
    PinsValid heap (pins vs) := by
  induction ok with
  | nil => simp [PinsValid,pins]
  | cons fits _ ih =>
    cases fits with
    | val => exact ih
    | ref typed =>
      intro a mem
      rcases List.mem_cons.mp mem with rfl | tail
      · obtain ⟨v,hv,_⟩ := heapOK _ _ typed
        exact ⟨v,hv⟩
      · exact ih a tail

private theorem call_parts {m : Module} {sig : Sig} (s : Stack m.globals m.layout vs (Sig.inputs sig ++ ts)) :
    sig.params.length ≤ vs.length ∧ Stack m.globals m.layout (vs.take sig.params.length) (Sig.inputs sig) ∧
      Stack m.globals m.layout (vs.drop sig.params.length) ts := by
  obtain ⟨xs,ys,rfl,hxs,hys,len⟩ := splitStack s
  have lengthEq : xs.length = sig.params.length := by simpa [Sig.inputs] using len
  simp [←lengthEq,hxs,hys]

private theorem types_toList (ts : List Ty) :
    (ts.foldr TyList.cons .nil).toList = ts := by
  induction ts <;> simp_all [TyList.toList]

private theorem function_form (v : Value) (typed : Typed globals v (.fn args out)) :
    ∃ label sig, v = .function label ∧ label.signature globals = some sig ∧
      Sig.inputs sig = args.reverse.map Port.owned ∧ sig.result = out := by
  generalize eq : Ty.fn args out = ty at typed
  cases typed <;> simp only [Ty.fn] at eq <;> try contradiction
  case function resolved modes =>
    rename_i sig label
    injection eq with inputs output
    have a := congrArg TyList.toList inputs
    simp only [types_toList] at a
    refine ⟨label,sig,rfl,resolved,?_,output.symm⟩
    simp only [Sig.inputs, a,List.map_reverse,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p mem
    simp [Formal.port,modes p mem]

/-- One independent control step succeeds and leaves a well-typed configuration.
The result holds even when the current call participates in mutual recursion. -/
theorem call_step_safe {m : Module} (moduleOK : BodyTyping m) (heapOK : HeapTyping m heap)
    (checked : Checks m result code ts) (operands : Stack m.globals m.layout vs ts)
    (continuation : ReturnsTo m heap finalTy frames result) :
    ∃ after, drive m heap (.active code vs frames) = some after ∧ Good m heap finalTy after := by
  cases checked with
  | ret =>
    cases operands with
    | cons fits _ =>
      cases fits with
      | val wt =>
        cases continuation with
        | halt => exact ⟨_,rfl,.final wt⟩
        | resume wait next _ rest => exact ⟨_,rfl,.active next (.cons (.val wt) wait) rest⟩
  | literal wt next => exact ⟨_,rfl,.active next (.cons (.val wt) operands) continuation⟩
  | copy atType _ next =>
    obtain ⟨v,atVal,typed⟩ := getSlot operands atType
    exact ⟨_,by simp [drive,atVal],.active next (.cons typed operands) continuation⟩
  | move atType next =>
    obtain ⟨v,atVal,typed⟩ := getSlot operands atType
    exact ⟨_,by simp [drive,atVal],.active next (.cons typed (eraseSlot operands _)) continuation⟩
  | drop next =>
    cases operands with
    | cons _ tail => exact ⟨_,rfl,.active next tail continuation⟩
  | share atType next =>
    obtain ⟨v,hv,_⟩ := heapOK _ _ atType
    exact ⟨_,by simp [drive,hv],.active next (.cons (.ref atType) operands) continuation⟩
  | load _ next =>
    cases operands with
    | cons h tail =>
      cases h with
      | ref atType =>
        obtain ⟨v,hv,typed⟩ := heapOK _ _ atType
        exact ⟨_,by simp [drive,hv],.active next (.cons (.val typed) tail) continuation⟩
  | add next =>
    cases operands with
    | cons a rem =>
      cases rem with
      | cons b tail =>
        cases a with
        | val ta =>
          cases ta
          cases b with
          | val tb => cases tb; exact ⟨_,rfl,.active next (.cons (.val .word) tail) continuation⟩
  | pair next =>
    cases operands with
    | cons r rem =>
      cases rem with
      | cons l tail =>
        cases r with
        | val tr =>
          cases l with
          | val tl => exact ⟨_,rfl,.active next (.cons (.val (.pair tl tr)) tail) continuation⟩
  | choose yes no =>
    cases operands with
    | cons h tail =>
      cases h with
      | val tb =>
        cases tb with
        | boolean =>
          rename_i bit
          cases bit with
          | true => exact ⟨_,rfl,.active yes tail continuation⟩
          | false => exact ⟨_,rfl,.active no tail continuation⟩
  | call resolved next =>
    obtain ⟨code,targetOK,bodyTyped⟩ := moduleOK _ _ resolved
    obtain ⟨enough,args,waiting⟩ := call_parts operands
    exact ⟨_,by simp [drive,resolved,targetOK,enough,guard],.active bodyTyped args
      (.resume waiting next (pins_valid heapOK args) continuation)⟩
  | @invoke k out ts args next =>
    obtain ⟨actual,rest,rfl,typedActual,typedRest,len⟩ := splitStack operands
    have lengths : actual.length = args.length := by simpa using len
    cases typedRest with
    | cons h waiting =>
      cases h with
      | val tv =>
        obtain ⟨key,sig,rfl,resolved,params,res⟩ := function_form _ tv
        obtain ⟨body,available,checkedBody⟩ := moduleOK _ _ resolved
        exact ⟨_,by simp [drive,←lengths,available],.active checkedBody (params ▸ typedActual)
          (.resume (ps := []) waiting (res ▸ next) (by simp [PinsValid]) continuation)⟩

inductive Prefix (m : Module) (heap : Heap) (entry : Config) : Config → Prop where
  | start : Prefix m heap entry entry
  | step : Prefix m heap entry c → drive m heap c = some d → Prefix m heap entry d

theorem control_prefix_safety (moduleOK : BodyTyping m) (heapOK : HeapTyping m heap)
    (init : Good m heap finalTy entry) (path : Prefix m heap entry c) :
    Good m heap finalTy c ∧
    ((∃ v, c = .final v ∧ Typed m.globals v finalTy) ∨ ∃ d, drive m heap c = some d) := by
  have safe : Good m heap finalTy c := by
    induction path with
    | start => exact init
    | step _ step ih =>
      cases ih with
      | final => simp [drive] at step
      | active tys vals k =>
        obtain ⟨_,other,good⟩ := call_step_safe moduleOK heapOK tys vals k
        cases other.symm.trans step
        exact good
  refine ⟨safe,?_⟩
  cases safe with
  | final typed => exact .inl ⟨_,rfl,typed⟩
  | active tys vals k =>
    obtain ⟨d,h,_⟩ := call_step_safe moduleOK heapOK tys vals k
    exact .inr ⟨d,h⟩

theorem initialize_call (moduleOK : BodyTyping m) (resolve : key.signature m.globals = some sig)
    (argsOK : Stack m.globals m.layout args (Sig.inputs sig)) :
    ∃ body, m.body key = some body ∧ Good m heap sig.result (.active body args []) := by
  obtain ⟨body,h,check⟩ := moduleOK _ _ resolve
  exact ⟨body,h,.active check argsOK .halt⟩

def CheckedBodies (m : Module) : Prop :=
  ∀ key sig, key.signature m.globals = some sig →
    ∃ body, m.body key = some body ∧ (checkCode m sig.result body (Sig.inputs sig)).isSome

theorem checked_control_prefix {m : Module} (checked : CheckedBodies m) (heapOK : HeapTyping m heap)
    (init : Good m heap finalTy entry) (path : Prefix m heap entry c) :
    Good m heap finalTy c ∧
    ((∃ v, c = .final v ∧ Typed m.globals v finalTy) ∨ ∃ d, drive m heap c = some d) := by
  apply control_prefix_safety _ heapOK init path
  intro key sig resolved
  obtain ⟨body,atLabel,good⟩ := checked key sig resolved
  cases h : checkCode m sig.result body (Sig.inputs sig) with
  | none => simp [h] at good
  | some cert => exact ⟨body,atLabel,cert.down⟩

private def examples : Module where
  globals
    | "id" => some ⟨[("A",false)], [⟨0,.owned,.var "A"⟩],.var "A"⟩
    | "inspect" => some ⟨[],[⟨0,.shared,.word⟩],.word⟩
    | "recur" => some ⟨[],[],.word⟩
    | _ => none
  body key := match key.name with
    | "id" => some .ret
    | "inspect" => some (.load .ret)
    | "recur" => some (.call ⟨"recur",[]⟩ .ret)
    | _ => none
  layout p := if p = ⟨0,[]⟩ then some .word else none

private def invokeId : Code := .literal (.function ⟨"id",[.word]⟩) (.literal (.word 42) (.invoke 1 .ret))

#guard (checkCode examples .word invokeId []).isSome
#guard (checkCode examples .bool invokeId []).isNone
#guard (checkCode examples .word (.literal (.function ⟨"inspect",[]⟩) .ret) []).isNone
#guard (checkCode examples .word (.call ⟨"recur",[]⟩ .ret) []).isSome
#guard (checkCode examples .word (.copy 0 .ret) [.owned .datum]).isNone
#guard (checkCode examples .word (.share ⟨0,[]⟩ (.call ⟨"inspect",[]⟩ .ret)) []).isSome

private def runSteps (fuel : Nat) (c : Config) : Option Config :=
  match fuel with
  | 0 => some c
  | n+1 => do
    let c ← drive examples (fun _ => some (.word 7)) c
    runSteps n c

#guard match runSteps 5 (.active invokeId [] []) with
  | some (.final (.word 42)) => true | _ => false
#guard match runSteps 20 (.active (.call ⟨"recur",[]⟩ .ret) [] []) with
  | some (.active _ _ ks) => ks.length == 20 | _ => false
#guard match runSteps 2 (.active (.share ⟨0,[]⟩ (.call ⟨"inspect",[]⟩ .ret)) [] []) with
  | some (.active _ _ [frame]) => decide (frame.pinned = [⟨0,[]⟩]) | _ => false

#print axioms checked_control_prefix
#print axioms call_step_safe
#print axioms control_prefix_safety

end Risp.CallMachine
