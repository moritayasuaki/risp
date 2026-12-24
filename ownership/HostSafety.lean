import OwnedStore
import CoreReader

namespace Risp.Host

open Risp.Core (Ty Sig Globals Mode)
open Risp.CallMachine (Value Arg Typed Port Label)
open Risp.Stdlib (Datum)
open Risp.OwnedStore (valueTree datumTree)
open Risp.Cleanup (count occurrence)

inductive Input where
  | unit | boolean (b : Bool) | word (n : UInt32) | symbol (s : String)
  | datum (d : HostDatum) | pair (l r : Input)
  deriving Repr, DecidableEq

open Risp.CallMachine (validSymbol datumValid)

def Input.valid : Input → Bool
  | .symbol s => validSymbol s
  | .datum d => d.valid
  | .pair l r => l.valid && r.valid
  | _ => true

def Input.type : Input → Ty
  | .unit => .unit
  | .boolean _ => .bool
  | .word _ => .word
  | .symbol _ => .symbol
  | .datum _ => .datum
  | .pair l r => .pair l.type r.type

def HostDatum.size : HostDatum → Nat
  | .cons l r => 1 + l.size + r.size
  | _ => 1

def Input.size : Input → Nat
  | .datum d => d.size
  | .pair l r => l.size + r.size
  | _ => 0

def decorate (fresh : Nat) : HostDatum → Datum
  | .nil => .nil fresh
  | .boolean b => .bool fresh b
  | .word n => .num fresh n
  | .symbol s => .sym fresh s
  | .cons h t => .cons fresh (decorate (fresh+1) h) (decorate (fresh+1+h.size) t)

def materialize (fresh : Nat) : Input → Value
  | .unit => .unit
  | .word n => .word n
  | .boolean b => .boolean b
  | .symbol s => .symbol s
  | .datum d => .datum (decorate fresh d)
  | .pair l r => .pair (materialize fresh l) (materialize (fresh+l.size) r)

def eraseDatum : Datum → HostDatum
  | .nil _ => .nil
  | .num _ n => .word n
  | .sym _ s => .symbol s
  | .bool _ b => .boolean b
  | .cons _ l r => .cons (eraseDatum l) (eraseDatum r)

def encode : Value → Option Input
  | .unit => some .unit
  | .word n => some (.word n)
  | .boolean b => some (.boolean b)
  | .symbol s => some (.symbol s)
  | .datum d => some (.datum (eraseDatum d))
  | .pair l r => return .pair (← encode l) (← encode r)
  | .function _ => none

private theorem erase_decorate (d : HostDatum) (fresh : Nat) : eraseDatum (decorate fresh d) = d := by
  induction d generalizing fresh <;> simp_all [eraseDatum,decorate]

theorem host_roundtrip (x : Input) (fresh : Nat) : encode (materialize fresh x) = some x := by
  induction x generalizing fresh <;> simp_all [materialize,encode,erase_decorate]

theorem decorate_valid (d : HostDatum) (fresh : Nat) :
    datumValid (decorate fresh d) = d.valid := by
  induction d generalizing fresh <;> simp_all [decorate,datumValid,HostDatum.valid]

theorem input_typed (x : Input) (fresh : Nat) (valid : x.valid = true) : Typed globals (materialize fresh x) x.type := by
  induction x generalizing fresh with
  | unit => exact .unit
  | boolean => exact .boolean
  | word => exact .word
  | symbol => exact .symbol valid
  | datum => exact .datum ((decorate_valid ..).trans valid)
  | pair _ _ l r =>
    simp [Input.valid] at valid
    exact .pair (l _ valid.1) (r _ valid.2)

def interval (t start len : Nat) := if start ≤ t ∧ t < start+len then 1 else 0

private theorem interval_zero (t start : Nat) : interval t start 0 = 0 := by
  unfold interval
  split <;> omega

private theorem interval_add (t start m n : Nat) :
    interval t start m + interval t (start+m) n = interval t start (m+n) := by
  unfold interval
  split <;> split <;> split <;> omega

private theorem one_token (t start : Nat) : occurrence t start = interval t start 1 := by
  unfold occurrence interval
  split <;> split <;> omega

theorem decorate_range (d : HostDatum) (fresh t : Nat) :
    count t (datumTree (decorate fresh d)) = interval t fresh d.size := by
  induction d generalizing fresh with
  | cons l r hl hr =>
    simp only [decorate,datumTree,count,HostDatum.size,hl,hr,one_token]
    rw [interval_add, Nat.add_assoc fresh 1 l.size, interval_add]
  | _ => exact one_token t fresh

theorem allocated_range (x : Input) (fresh t : Nat) :
    count t (valueTree (materialize fresh x)) = interval t fresh x.size := by
  induction x generalizing fresh with
  | datum d => exact decorate_range d fresh t
  | pair l r hl hr => simp [materialize,valueTree,count,hl,hr,Input.size,interval_add]
  | _ => simp [materialize,valueTree,count,interval_zero,Input.size]

private theorem copy_has_no_tokens (x : Input) (cp : x.type.copyable [] = true) : x.size = 0 := by
  induction x with
  | pair _ _ la lb =>
    simp [Input.type,Ty.copyable] at cp
    simp [Input.size,la cp.1,lb cp.2]
  | datum => contradiction
  | _ => rfl

structure Actual where
  root : Nat
  declared : Ty
  backing : Option Value
  arg : Arg
  deriving Repr

def pass (root token : Nat) (mode : Mode) (x : Input) : Actual :=
  let v := materialize token x
  if mode = .shared then ⟨root,x.type,some v,.ref ⟨root,[]⟩⟩
  else ⟨root,x.type,if x.type.copyable [] then some v else none,.val v⟩

def ownedCount (t : Nat) (a : Actual) : Nat :=
  (match a.backing with | none => 0 | some v => count t (valueTree v)) +
  (match a.arg with | .ref _ => 0 | .val v => count t (valueTree v))

theorem pass_accounts_once (x : Input) (root token t : Nat) (mode : Mode) :
    ownedCount t (pass root token mode x) = interval t token x.size := by
  by_cases shared : mode = .shared
  · simp [ownedCount,pass,shared,allocated_range]
  · cases cp : x.type.copyable [] with
    | false => simp [ownedCount,pass,shared,cp,allocated_range]
    | true => simp [ownedCount,pass,shared,cp,allocated_range,copy_has_no_tokens x cp,interval]

def decodeArgs (root token : Nat) : List Risp.Core.Formal → List Input → Option (List Actual)
  | [], [] => some []
  | f::fs, x::xs => do
    guard (x.valid = true ∧ f.ty = x.type)
    let rest ← decodeArgs (root+1) (token+x.size) fs xs
    return pass root token f.mode x :: rest
  | _, _ => none

def width : List Input → Nat
  | [] => 0
  | x :: xs => x.size + width xs

theorem fresh_actuals (h : decodeArgs root token fs inputs = some args) :
    args.map Actual.root = List.range' root inputs.length ∧
    ∀ t, (args.map (ownedCount t)).sum = interval t token (width inputs) := by
  induction inputs generalizing fs args root token with
  | nil =>
    cases fs <;> simp [decodeArgs] at h
    subst args
    simp [interval_zero,width]
  | cons x xs ih =>
    cases fs with
    | nil => simp [decodeArgs] at h
    | cons f fs =>
      by_cases ok : x.valid = true ∧ f.ty = x.type
      · cases go : decodeArgs (root+1) (token+x.size) fs xs with
        | none => simp [decodeArgs,guard,ok,go] at h
        | some tail =>
          simp [decodeArgs,guard,ok,go] at h
          subst args
          obtain ⟨roots,distinct⟩ := ih go
          constructor
          · simp [List.range',roots,pass]; split <;> rfl
          · intro t; simp [width,pass_accounts_once,distinct,interval_add]
      · simp [decodeArgs,guard,ok, failure] at h

def portable : Ty → Bool
  | .pair l r => portable l && portable r
  | .function .. | .var _ => false
  | _ => true

def decodeRequest (globals : Globals) (exported : List String) (f : Label) (inputs : List Input) :
    Option (Sig × List Actual) := do
  guard (f.name ∈ exported ∧ f.args.all (Ty.scoped []) = true)
  let s ← f.signature globals
  guard (portable s.result = true)
  let args ← decodeArgs 0 0 s.params inputs
  return (s,args)

theorem request_ownership (h : decodeRequest globals exported f inputs = some (s,args)) :
    args.map Actual.root = List.range' 0 inputs.length ∧
    ∀ t, (args.map (ownedCount t)).sum = if t < width inputs then 1 else 0 := by
  unfold decodeRequest at h
  simp only [guard] at h
  split at h
  · cases hs : f.signature globals with
    | none => simp [hs] at h
    | some sig =>
      by_cases yes : portable sig.result = true
      · cases ha : decodeArgs 0 0 sig.params inputs with
        | none => simp [hs,yes,ha] at h
        | some actuals =>
          simp [hs,yes,ha] at h
          rcases h with ⟨rfl,rfl⟩
          simpa [interval] using fresh_actuals ha
      · simp [hs,yes,failure] at h
  · simp [failure] at h

#guard !(Input.datum (.cons (.symbol "bad!") .nil)).valid
#guard !(Input.pair (.symbol "x?") .unit).valid
#guard (Input.datum (.cons (.symbol "absent-but-valid") (.word 17))).valid

#print axioms host_roundtrip
#print axioms request_ownership

end Risp.Host

namespace Risp.Host

open Risp.Core (Ty Globals)
open Risp.CallMachine (Value Typed Fits Stack)
open Risp.Flow (Place)

private theorem backing_typed (h : decodeArgs root fresh fs xs = some actuals)
    (mem : a ∈ actuals) (hv : a.backing = some v) : Typed globals v a.declared := by
  induction xs generalizing root fresh fs actuals with
  | nil =>
    cases fs <;> simp [decodeArgs] at h
    subst actuals; contradiction
  | cons x xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      by_cases good : x.valid = true ∧ f.ty = x.type
      · cases ht : decodeArgs (root+1) (fresh+x.size) fs xs with
        | none => simp [decodeArgs,guard,good,ht] at h
        | some tail =>
          simp [decodeArgs,guard,good,ht] at h
          subst actuals
          rcases List.mem_cons.mp mem with rfl | later
          · by_cases shared : f.mode = .shared <;> cases cp : x.type.copyable [] <;>
              simp [pass,shared,cp] at hv ⊢ <;> subst v <;> exact input_typed _ _ good.1
          · exact ih ht later
      · simp [decodeArgs,guard,good,failure] at h

def lookupRoot (args : List Actual) (p : Place) :=
  if p.fields.isEmpty then args.find? (fun a => a.root == p.root) else none

def heap (args : List Actual) : Risp.CallMachine.Heap :=
  fun p => (lookupRoot args p).bind Actual.backing

def layout (args : List Actual) : Risp.CallMachine.Layout :=
  fun p => (lookupRoot args p).bind fun a => if a.backing.isSome then some a.declared else none

private theorem root_found (unique : (args.map Actual.root).Nodup) (mem : a ∈ args) :
    lookupRoot args ⟨a.root,[]⟩ = some a := by
  simp only [lookupRoot,List.isEmpty_nil,ite_true]
  induction args with
  | nil => contradiction
  | cons b bs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | member
    · simp
    · have different : b.root ≠ a.root := by
        intro eq
        exact unique.1 (eq ▸ List.mem_map_of_mem member)
      rw [List.find?_cons_of_neg (by simpa using different)]; exact ih unique.2 member

theorem heap_initialized {m : Risp.CallMachine.Module}
    (decoded : decodeArgs root fresh fs xs = some actuals) (layoutOK : m.layout = layout actuals) :
    Risp.CallMachine.HeapTyping m (heap actuals) := by
  intro p t found
  rw [layoutOK] at found
  cases ha : lookupRoot actuals p with
  | none => simp [layout,ha] at found
  | some a =>
    cases hv : a.backing with
    | none => simp [layout,ha,hv] at found
    | some v =>
      have mem : a ∈ actuals := by
        unfold lookupRoot at ha
        split at ha
        · exact List.mem_of_find?_eq_some ha
        · contradiction
      simp [layout,ha,hv] at found
      subst t
      exact ⟨v,by simp [heap,ha,hv],backing_typed decoded mem hv⟩

private theorem decoded_operands (globals : Globals) (h : decodeArgs root fresh fs xs = some actuals)
    (ready : ∀ a ∈ actuals, a.backing.isSome → target ⟨a.root,[]⟩ = some a.declared) :
    Stack globals target (actuals.map Actual.arg) (fs.map Risp.CallMachine.Formal.port) := by
  induction xs generalizing root fresh fs actuals with
  | nil =>
    cases fs <;> simp [decodeArgs] at h
    subst actuals; exact .nil
  | cons x xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      by_cases good : x.valid = true ∧ f.ty = x.type
      · cases ht : decodeArgs (root+1) (fresh+x.size) fs xs with
        | none => simp [decodeArgs,guard,good,ht] at h
        | some tail =>
          simp [decodeArgs,guard,good,ht] at h
          subst actuals
          refine .cons ?_ (ih ht fun a inside => ready a (List.mem_cons_of_mem _ inside))
          by_cases shared : f.mode = .shared
          · have bound := ready (pass root fresh f.mode x) List.mem_cons_self (by simp [pass,shared])
            simpa [pass,shared,Risp.CallMachine.Formal.port,good.2] using Fits.ref bound (globals := globals)
          · simpa [pass,shared,Risp.CallMachine.Formal.port,good.2] using
              Fits.val (layout := target) (input_typed (globals := globals) x fresh good.1)
      · simp [decodeArgs,guard,good,failure] at h

private theorem append_stack (l : Stack g env xs as) (r : Stack g env ys bs) :
    Stack g env (xs ++ ys) (as ++ bs) := by
  induction l with
  | nil => exact r
  | cons v _ ih => exact .cons v ih

private theorem reverse_stack (h : Stack g env xs as) : Stack g env xs.reverse as.reverse := by
  induction h with
  | nil => exact .nil
  | cons v _ ih => simpa using append_stack ih (.cons v .nil)

theorem decoded_call_entry {m : Risp.CallMachine.Module}
    (decoded : decodeArgs 0 0 sig.params xs = some actuals)
    (layoutOK : m.layout = layout actuals) (bodyOK : Risp.CallMachine.BodyTyping m)
    (atEntry : key.signature m.globals = some sig) :
    ∃ body, m.body key = some body ∧
      Risp.StoreSafety.DriverOK m sig.result ⟨heap actuals,
        .active body (actuals.map Actual.arg).reverse []⟩ := by
  have unique : (actuals.map Actual.root).Nodup := by
    rw [(fresh_actuals decoded).1]; exact List.nodup_range'
  have args := decoded_operands m.globals decoded (target := m.layout) (by
    intro a mem has; simp [layoutOK,layout,root_found unique mem,has])
  obtain ⟨body,found,state⟩ := Risp.CallMachine.initialize_call (heap := heap actuals) bodyOK atEntry
    (reverse_stack args)
  exact ⟨body,found,heap_initialized decoded layoutOK,state⟩

#print axioms decoded_call_entry

end Risp.Host

namespace Risp.Host

open Risp.Core (Ty)
open Risp.CallMachine (Value Typed datumValid)

private theorem erase_valid (d : Risp.Stdlib.Datum) : (eraseDatum d).valid = datumValid d := by
  induction d <;> simp_all [eraseDatum,HostDatum.valid,datumValid]

theorem encode_portable (valueOK : Typed globals v ty) (hostType : portable ty = true) :
    ∃ x, encode v = some x ∧ x.type = ty ∧ x.valid = true := by
  induction valueOK with
  | unit => exact ⟨.unit,rfl,rfl,rfl⟩
  | boolean => exact ⟨.boolean _,rfl,rfl,rfl⟩
  | word => exact ⟨.word _,rfl,rfl,rfl⟩
  | symbol nameOK => exact ⟨.symbol _,rfl,rfl,nameOK⟩
  | datum spelling => exact ⟨.datum _,rfl,rfl,(erase_valid _).trans spelling⟩
  | function => contradiction
  | pair _ _ l r =>
    simp only [portable,Bool.and_eq_true] at hostType
    obtain ⟨a,ha,ta,va⟩ := l hostType.1
    obtain ⟨b,hb,tb,vb⟩ := r hostType.2
    exact ⟨.pair a b,by simp [encode,ha,hb],by simp [Input.type,ta,tb],by simp [Input.valid,va,vb]⟩

theorem request_parts (h : decodeRequest globals exported f inputs = some (sig,args)) :
    f.signature globals = some sig ∧ portable sig.result = true ∧ decodeArgs 0 0 sig.params inputs = some args := by
  unfold decodeRequest at h
  simp only [guard] at h
  split at h
  · cases hs : f.signature globals with
    | none => simp [hs] at h
    | some s =>
      by_cases yes : portable s.result = true
      · cases ha : decodeArgs 0 0 s.params inputs with
        | none => simp [hs,yes,ha] at h
        | some as =>
          simp [hs,yes,ha] at h
          rcases h with ⟨rfl,rfl⟩
          exact ⟨rfl,yes,ha⟩
      · simp [hs,yes,failure] at h
  · simp [failure] at h

/-- Compose a validated portable request with the ground control driver. All
finite prefixes of the call either extend or return an encodable value of the
declared instantiated result type, including valid symbols in nested datums. -/
theorem portable_call_prefix {m : Risp.CallMachine.Module}
    (request : decodeRequest m.globals exported entry inputs = some (sig,actuals))
    (layoutOK : m.layout = layout actuals) (bodies : Risp.CallMachine.BodyTyping m) :
    ∃ body, m.body entry = some body ∧ ∀ state,
      Risp.StoreSafety.Reached m ⟨heap actuals,.active body (actuals.map Actual.arg).reverse []⟩ state →
      ((∃ v x, state.control = .final v ∧ encode v = some x ∧ x.type = sig.result ∧ x.valid = true) ∨
        ∃ continuation, Risp.StoreSafety.Transition m state continuation) := by
  obtain ⟨label,resultType,args⟩ := request_parts request
  obtain ⟨code,body,ok⟩ := decoded_call_entry args layoutOK bodies label
  refine ⟨code,body,fun s path => ?_⟩
  rcases (Risp.StoreSafety.driver_prefix_safety bodies ok path).2 with ⟨v,final,typed⟩ | more
  · obtain ⟨x,encoded,shape,spell⟩ := encode_portable typed resultType
    exact .inl ⟨v,x,final,encoded,shape,spell⟩
  · exact .inr more

#print axioms encode_portable
#print axioms portable_call_prefix

end Risp.Host
