import CoreSource
import Loans

namespace Risp.Core.Graph
open Risp.Flow (Place)
open Risp.Loans (Footprint Event)
abbrev Memory := Risp.Flow.MemOp Unit Unit

structure Point where
  memory : Memory
  access : Event Nat
  successors : List Nat

structure Builder where
  nodes : Array Point := #[]
  leaves : Array Place := #[]
  loans : Array Footprint := #[]

abbrev Handles := List (Nat × Nat)

def address (p : Path) : Place := ⟨p.root,p.fields⟩
private def root (x : Nat) : Place := ⟨x,[]⟩

def layout (p : Place) : Ty → List Place
  | .pair a b => layout ⟨p.root,p.fields ++ [false]⟩ a ++ layout ⟨p.root,p.fields ++ [true]⟩ b
  | _ => [p]

structure Labels where
  leaves : Array Place := #[]
  loans : Array Footprint := #[]

abbrev Describe := StateT Labels (Except String)

def guardFor (env : Handles) (x : Nat) : Describe Nat := do
  let some g := env.lookup x | throw "unknown protecting identity"
  return g

def issue (place : Place) (exclusive : Bool) : Describe Nat := do
  let s ← get
  set {s with loans := s.loans.push ⟨place,exclusive⟩}
  return s.loans.size

/- A source expression has one lexical continuation. A sequence shares that
continuation with its last part; all alternatives of a choice share one join.
Loan identities have already been resolved at this layer. -/
mutual
inductive Region where
  | empty
  | action (memory : Memory) (access : Event Nat)
  | seq (first second : Region)
  | choice (memory : Memory) (access : Event Nat) (alternatives : Alternatives)
inductive Alternatives where
  | last (arm : Region)
  | more (arm : Region) (rest : Alternatives)
end

private def binding (x : Nat) (ty : Ty) (body : Region) : Describe Region := do
  modify fun s => {s with leaves := s.leaves ++ (layout (root x) ty).toArray}
  return .seq (.action (.assignRoot x (fun _ => ())) .pass) body

abbrev BuildChild := Handles → Describe Region

def describeNode (program : Program) (op : Op) (xs : List (Op × BuildChild))
    (env : Handles) : Describe Region := do
  match op,xs with
  | .owner p copy,[] =>
    let loc := address p
    return .action (if copy then .read loc else .move loc) (.owner loc (!copy))
  | .bind x _ ty _,[v,b] =>
    let tail ← binding x ty (← b.2 env)
    return .seq (← v.2 env) tail
  | .borrow x unique p via _,[b] =>
    let target := address p
    let g ← issue target unique
    let body ← b.2 ((x,g)::env)
    let projected ← match via with
      | none => pure target
      | some n => do
        let some v := program.views n | throw "unknown projection"
        pure {target with fields := target.fields ++ v.projection}
    return .seq (.action (.read target) (.issue g projected)) body
  | .load x,[] | .touch x,[] | .reborrow x,[] => return .action .idle (.use (← guardFor env x) false)
  | .write x,[v] =>
    let g ← guardFor env x
    return .seq (← v.2 env) (.action .idle (.use g true))
  | .setRoot x,[v] =>
    return .seq (← v.2 env) (.action (.assignRoot x (fun _ => ())) (.owner (root x) true))
  | .replace p,[v] =>
    return .seq (← v.2 env) (.action (.replace (address p) (fun _ => ())) (.owner (address p) true))
  | .branch _,[c,a,b] =>
    let l ← a.2 env
    let r ← b.2 env
    return .seq (← c.2 env) (.choice .idle .pass (.more l (.last r)))
  | .call ..,as =>
    let actuals ← as.mapM fun a => do
      match a.1 with
      | .share p => return (a,some (← issue (address p) false))
      | .reborrow x => return (a,some (← guardFor env x))
      | _ => return (a,none)
    actuals.foldrM (fun (a,id) tail => do
      match a.1,id with
      | .share p,some g => return .seq (.action (.read (address p)) (.issue g (address p))) tail
      | _,_ => return .seq (← a.2 env) tail) (.action .idle (.dispatch (actuals.filterMap Prod.snd)))
  | .inspect pat handle _,es =>
    let (scrutinee,arms) ← match handle,es with
      | some _,arms => pure (none,arms)
      | none,s::arms => pure (some s,arms)
      | _,_ => throw "missing scrutinee"
    let [nilArm,boolean,num,symbol,cons] := arms | throw "missing case arm"
    let z ← nilArm.2 env
    let b ← binding pat.boolId .bool (← boolean.2 env)
    let n ← binding pat.numId .word (← num.2 env)
    let s ← binding pat.symId .symbol (← symbol.2 env)
    let branches := fun c => Alternatives.more z (.more b (.more n (.more s (.last c))))
    match handle,scrutinee with
    | some x,none =>
      let g ← guardFor env x
      let c ← cons.2 ((pat.headId,g)::(pat.tailId,g)::env)
      return .choice .idle (.use g false) (branches c)
    | none,some x =>
      let c ← binding pat.headId .datum (← binding pat.tailId .datum (← cons.2 env))
      return .seq (← x.2 env) (.choice .idle .pass (branches c))
    | _,_ => throw "invalid match mode"
  | _,_ => xs.foldrM (fun x tail => do return .seq (← x.2 env) tail) .empty

mutual
  def describe (p : Program) : Term → Op × BuildChild
    | .node op _ children => (op,describeNode p op (describeChildren p children))
  def describeChildren (p : Program) : Forest → List (Op × BuildChild)
    | .nil => []
    | .cons child siblings => describe p child :: describeChildren p siblings
end

def termRegion (p : Program) (env : Handles) (term : Term) := (describe p term).2 env

def functionRegion (program : Program) (f : Definition) : Describe Region := do
  let mut handles := []
  for p in f.sig.params do
    if p.mode = Mode.shared then
      let g ← issue (root p.id) false
      handles := (p.id,g)::handles
  let body ← termRegion program handles f.body
  f.sig.params.foldrM (fun (p : Formal) tail => do
    if p.mode = Mode.shared then
      return .seq (.action .idle (.issue (← guardFor handles p.id) (root p.id))) tail
    else binding p.id p.ty tail) body

/- Compile backwards into an append-only table; joins are allocated only once.
The first arm is emitted first, and successor slots preserve source arm order. -/
mutual
def Region.emit : Region → Nat → Array Point → Nat × Array Point
  | .empty, k, b => (k,b)
  | .action mem access, k, b => (b.size,b.push ⟨mem,access,[k]⟩)
  | .seq l r, k, b =>
    let (mid,b') := r.emit k b
    l.emit mid b'
  | .choice mem access arms, k, b =>
    let (entries,b') := arms.emit k b
    (b'.size,b'.push ⟨mem,access,entries⟩)
def Alternatives.emit : Alternatives → Nat → Array Point → List Nat × Array Point
  | .last t, k, b =>
    let (entry,b') := t.emit k b
    ([entry],b')
  | .more t ts, k, b =>
    let (entry,b') := t.emit k b
    let (rest,b'') := ts.emit k b'
    (entry::rest,b'')
end

abbrev Gen := StateT Builder (Except String)

def compile (p : Program) (env : Handles) (term : Term) (k : Nat) : Gen Nat := fun b => do
  let (region,labels) ← (termRegion p env term).run ⟨b.leaves,b.loans⟩
  let (entry,nodes) := region.emit k b.nodes
  return (entry,⟨nodes,labels.leaves,labels.loans⟩)

def build (p : Program) (f : Definition) : Except String (Nat × Builder) := do
  let (region,labels) ← (functionRegion p f).run {}
  let (entry,nodes) := region.emit 0 #[⟨.idle,.pass,[]⟩]
  return (entry,⟨nodes,labels.leaves,labels.loans⟩)

structure Tables where
  nodes : Nat
  leaves : Nat
  handles : Nat
  memory : Risp.Flow.Resolved nodes leaves Unit
  loans : Risp.Loans.Program nodes handles

/-- Forget the finite indices without changing the event seen by the checker. -/
def rawEvent : Event (Fin h) → Event Nat
  | .pass => .pass
  | .owner p u => .owner p u
  | .use g u => .use g.val u
  | .issue g p => .issue g.val p
  | .dispatch gs => .dispatch (gs.map Fin.val)

def typedMemory (l : Nat) : Memory → Risp.Flow.MemOp (Fin l) Unit
  | .idle => .idle
  | .read p => .read p
  | .move p => .move p
  | .replace p _ => .replace p (fun _ => ())
  | .assignRoot r _ => .assignRoot r (fun _ => ())

private def bounded (limit : Nat) (xs : List Nat) := xs.all (· < limit)

private def boundedList (limit : Nat) (xs : List Nat) (ok : bounded limit xs) : List (Fin limit) :=
  xs.attach.map fun x => ⟨x.val,of_decide_eq_true (List.all_eq_true.mp ok x.val x.property)⟩

private theorem boundedList_erase (limit : Nat) (xs : List Nat) (ok : bounded limit xs) :
    (boundedList limit xs ok).map Fin.val = xs := by simp [boundedList,List.map_map,Function.comp_def]

private def validEvent (limit : Nat) : Event Nat → Bool
  | .pass | .owner .. => true
  | .use g _ | .issue g _ => g < limit
  | .dispatch gs => bounded limit gs

private def typedEvent (limit : Nat) : (ev : Event Nat) → validEvent limit ev → Event (Fin limit)
  | .pass,_ => .pass
  | .owner p u,_ => .owner p u
  | .use g u,h => .use ⟨g,of_decide_eq_true h⟩ u
  | .issue g p,h => .issue ⟨g,of_decide_eq_true h⟩ p
  | .dispatch gs,h => .dispatch (boundedList limit gs h)

private theorem typedEvent_erase (limit : Nat) (e : Event Nat) (h : validEvent limit e) :
    rawEvent (typedEvent limit e h) = e := by
  cases e with
  | dispatch gs => exact congrArg Event.dispatch (boundedList_erase limit gs h)
  | _ => rfl

/-- Materialization changes only the index types of nodes and loan identities. -/
structure Matches (entry : Nat) (b : Builder) (t : Tables) : Prop where
  size : t.nodes = b.nodes.size
  memoryEntry : t.memory.entry.val = entry
  loanEntry : t.loans.entry = t.memory.entry
  noInitialized : ∀ l, t.memory.initialized l = false
  edges : ∀ i : Fin t.nodes, t.loans.succ i = t.memory.succ i
  points : ∀ i : Fin t.nodes, ∃ p, b.nodes[i.val]? = some p ∧
    (t.memory.succ i).map Fin.val = p.successors ∧ rawEvent (t.loans.event i) = p.access ∧
    t.memory.op i = typedMemory t.leaves p.memory

private def resolveTables {b : Builder} (entry : Fin b.nodes.size)
    (valid : ∀ i : Fin b.nodes.size, bounded b.nodes.size b.nodes[i].successors &&
      validEvent b.loans.size b.nodes[i].access) : Tables :=
  let entries := Vector.ofFn fun (i : Fin b.nodes.size) =>
    (boundedList _ _ (Bool.and_eq_true_iff.mp (valid i)).1,typedEvent _ _ (Bool.and_eq_true_iff.mp (valid i)).2)
  let memory := Risp.Flow.Resolved.mk (fun i => typedMemory b.leaves.size b.nodes[i].memory)
    (fun i => entries[i].1) (fun l => b.leaves[l]) entry (fun _ => false)
  let loans := Risp.Loans.Program.mk (fun g => b.loans[g]) (fun i => entries[i].2) memory.succ entry
  ⟨_,_,_,memory,loans⟩

def materialize (entry : Nat) (b : Builder) : Except String Tables :=
  if en : entry < b.nodes.size then
    if valid : ∀ i : Fin b.nodes.size, bounded b.nodes.size b.nodes[i].successors &&
        validEvent b.loans.size b.nodes[i].access then .ok (resolveTables ⟨entry,en⟩ valid)
    else .error "index outside graph"
  else .error "index outside graph"

theorem materialize_matches (h : materialize entry b = .ok t) : Matches entry b t := by
  unfold materialize at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  refine ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun i => ⟨b.nodes[i.val]'i.isLt,?_,?_,?_,rfl⟩⟩
  · exact Array.getElem?_eq_getElem i.isLt
  · simp [resolveTables,boundedList_erase] <;> rfl
  · simp [resolveTables,typedEvent_erase] <;> rfl

def tables (program : Program) (f : Definition) : Except String Tables := do
  let (entry,graph) ← build program f
  materialize entry graph

structure FlowProof where
  graph : Tables
  known : Risp.Flow.Facts graph.nodes graph.leaves
  live : Risp.Loans.Liveness graph.nodes graph.handles
  initialized : graph.memory.check = some known
  protectedLoans : graph.loans.check = some live

def verify (program : Program) (d : Definition) : Except String FlowProof := do
  let graph ← tables program d
  match hi : graph.memory.check, hl : graph.loans.check with
  | some i,some l => return ⟨graph,i,l,hi,hl⟩
  | _,_ => throw "StaticError: missing initialization or conflicting live loan"

structure CheckedModule where
  source : Source.Certificate
  accounted : source.image.defs.all (fun d => (verify source.image.program d).toBool) = true

def prepare (bytes : ByteArray) : Except String CheckedModule := do
  let source ← Source.prepare bytes
  if ok : source.image.defs.all (fun d => (verify source.image.program d).toBool) then
    return ⟨source,ok⟩
  else throw "StaticError: missing initialization or conflicting live loan"

theorem every_body_verified (m : CheckedModule) (d : Definition) (mem : d ∈ m.source.image.defs) :
    ∃ cert, verify m.source.image.program d = .ok cert := by
  have h := List.all_eq_true.mp m.accounted d mem
  cases v : verify m.source.image.program d with
  | error x => simp [v,Except.toBool] at h
  | ok p => exact ⟨p,rfl⟩

theorem verified_graph_origin (good : verify program body = .ok p) :
    tables program body = .ok p.graph := by
  unfold verify at good
  cases ht : tables program body with
  | error ex => simp [ht,bind,Except.bind] at good
  | ok g =>
    simp only [ht,bind,Except.bind] at good
    split at good <;> simp_all [pure,Except.pure,throw]
    cases good; rfl

theorem safe_memory_prefix (p : FlowProof)
    {n : Fin p.graph.nodes} {initial state : Risp.Flow.Store (Fin p.graph.leaves) Unit}
    (init : Risp.Flow.Present (fun k => p.graph.memory.initialized k = true) initial)
    (steps : Risp.Flow.Reach (p.graph.memory.graph p.known) p.graph.memory.entry initial n state) :
    Risp.Flow.Present ((p.graph.memory.graph p.known).must n) state ∧
      ∃ next, Risp.Flow.MemStep p.graph.memory.addr (p.graph.memory.op n) state next :=
  Risp.Flow.checked_graph_safe p.initialized init steps

theorem safe_loan_prefix (p : FlowProof) {n : Fin p.graph.nodes} {state : Risp.Loans.Handles p.graph.handles}
    (reached : Risp.Loans.Reach p.graph.loans n state) :
    Risp.Loans.Intact p.graph.loans (p.live n) state ∧
      ∃ next, Risp.Loans.Step (p.graph.loans.event n) state next :=
  Risp.Loans.checked_loans_safe p.protectedLoans reached

#print axioms every_body_verified
#print axioms verified_graph_origin
#print axioms safe_memory_prefix
#print axioms safe_loan_prefix
end Risp.Core.Graph
