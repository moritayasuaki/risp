import CoreTypes

namespace Risp.Core

inductive Slot where
  | owner (ty : Ty) (writable : Bool)
  | handle (ty : Ty) (unique : Bool)
  deriving Inhabited, DecidableEq, Repr

abbrev Env := List (Nat × Slot)

structure Path where
  root : Nat
  fields : List Bool
  deriving Repr, Inhabited, DecidableEq

def select : Ty → List Bool → Option Ty
  | t, [] => some t
  | .pair l r, k :: ks => select (if k then r else l) ks
  | _, _ :: _ => none

def place (env : Env) (p : Path) : Option (Ty × Bool) := do
  let .owner t m ← env.lookup p.root | none
  return (← select t p.fields, m)

inductive OperandType where
  | value (ty : Ty)
  | descriptor (ty : Ty)
  deriving Repr, Inhabited, DecidableEq

def OperandType.ty : OperandType → Ty
  | .value t | .descriptor t => t

abbrev Request := Env × OperandType

/-- A product primitive carries its two component types, as in resolved IR. -/
inductive Prim where
  | pair (a b : Ty) | cons | toBoolDatum | toNumDatum | toSymDatum
  | add | isZero | symbolEqual
  deriving Inhabited, Repr

def Prim.interface : Prim → List Ty × Ty
  | .pair a b => ([a,b], .pair a b)
  | .cons => ([.datum,.datum],.datum)
  | .toBoolDatum => ([.bool],.datum)
  | .toNumDatum => ([.word],.datum)
  | .toSymDatum => ([.symbol],.datum)
  | .add => ([.word,.word],.word)
  | .isZero => ([.word],.bool)
  | .symbolEqual => ([.symbol,.symbol],.bool)

inductive Lit where
  | unit | bool (b : Bool) | word (w : UInt32) | symbol (s : String) | quoted (payload : Risp.Host.HostDatum)
  deriving Inhabited, Repr

def Lit.ty : Lit → Ty
  | .unit => .unit | .bool _ => .bool | .word _ => .word | .symbol _ => .symbol | .quoted _ => .datum

def Lit.valid : Lit → Bool
  | .symbol s => Risp.LastUse.Front.validSymbol s
  | .quoted d => d.valid
  | _ => true

inductive Constant where
  | literal (value : Lit)
  | pair (left right : Constant)
  deriving Inhabited, Repr

def Constant.type : Constant → Ty
  | .literal l => l.ty
  | .pair l r => .pair l.type r.type

def Constant.valid : Constant → Bool
  | .literal l => l.valid
  | .pair a b => a.valid && b.valid

structure ViewSig where
  unique : Bool
  input : Ty
  output : Ty
  projection : List Bool
  constants : List Constant := []
  deriving Inhabited, Repr

structure Program where
  globals : Globals
  views : String → Option ViewSig

structure Patterns where
  boolId : Nat
  numId : Nat
  symId : Nat
  headId : Nat
  tailId : Nat
  deriving Repr, Inhabited

/-- Blocks lower to nested bindings, borrows and statement/result sequences.
    A shared-argument marker is represented at its argument occurrence. Lambda
    labels name separately checked closed definitions. -/
inductive Op where
  | literal (lit : Lit)
  | owner (p : Path) (copy : Bool)
  | load (id : Nat)
  | prim (p : Prim)
  | branch (result : Ty)
  | bind (id : Nat) (writable : Bool) (ty result : Ty)
  | borrow (id : Nat) (unique : Bool) (p : Path) (via : Option String) (result : Ty)
  | block (result : Ty)
  | sequence (result : Ty)
  | setRoot (id : Nat) | replace (p : Path) | write (id : Nat)
  | touch (id : Nat) | drop (input : Ty)
  | call (label : String) (args : List Ty)
  | pointer (label : String) (args : List Ty)
  | invoke (args : List Ty) (result : Ty)
  | share (p : Path) | reborrow (id : Nat)
  | inspect (patterns : Patterns) (handle : Option Nat) (result : Ty)
  deriving Repr, Inhabited

def Op.scoped (bs : Bounds) : Op → Bool
  | .literal l => l.valid
  | .prim (.pair a b) => a.scoped bs && b.scoped bs
  | .branch t | .block t | .sequence t | .drop t | .inspect _ _ t | .borrow _ _ _ _ t => t.scoped bs
  | .bind _ _ a r => a.scoped bs && r.scoped bs
  | .call _ ts | .pointer _ ts => ts.all (Ty.scoped bs)
  | .invoke ts r => ts.all (Ty.scoped bs) && r.scoped bs
  | _ => true

def vals (env : Env) (ts : List Ty) : List Request := ts.map (fun t => (env,.value t))

def actuals (env : Env) (ps : List Formal) : List Request :=
  ps.map fun p => (env,if p.mode = .shared then .descriptor p.ty else .value p.ty)

def armRequests (env : Env) (p : Patterns) (shared : Bool) (t : Ty) : List Request :=
  let child := if shared then Slot.handle .datum false else .owner .datum false
  [(env,.value t), ((p.boolId,.owner .bool false)::env,.value t),
   ((p.numId,.owner .word false)::env,.value t), ((p.symId,.owner .symbol false)::env,.value t),
   ((p.headId,child)::(p.tailId,child)::env,.value t)]

/-- A local structural rule has an explicit conclusion and ordered child
    judgments. It admits malformed operators and environments as inputs. -/
inductive Rule (P : Program) (bs : Bounds) (e : Env) : Op → List Request → OperandType → Prop where
  | literal : Rule P bs e (.literal l) [] (.value l.ty)
  | owner (path : place e p = some (t,m)) (annot : copy = t.copyable bs) :
      Rule P bs e (.owner p copy) [] (.value t)
  | load (handle : e.lookup binderId = some (.handle t m)) (mayCopy : Copy bs t) :
      Rule P bs e (.load binderId) [] (.value t)
  | prim : Rule P bs e (.prim p) (vals e p.interface.1) (.value p.interface.2)
  | branch : Rule P bs e (.branch t) (vals e [.bool,t,t]) (.value t)
  | bind : Rule P bs e (.bind binderId m a t) [(e,.value a),((binderId,.owner a m)::e,.value t)] (.value t)
  | borrow (path : place e p = some (a,m)) (mutable : unique = true → m = true) :
      Rule P bs e (.borrow binderId unique p none t) [((binderId,.handle a unique)::e,.value t)] (.value t)
  | via (sig : P.views v = some s) (path : place e p = some (s.input,m))
      (mutable : s.unique = true → m = true) :
      Rule P bs e (.borrow binderId s.unique p (some v) t) [((binderId,.handle s.output s.unique)::e,.value t)] (.value t)
  | block : Rule P bs e (.block t) (vals e [t]) (.value t)
  | sequence : Rule P bs e (.sequence t) (vals e [.unit,t]) (.value t)
  | setRoot (found : e.lookup binderId = some (.owner t true)) :
      Rule P bs e (.setRoot binderId) (vals e [t]) (.value .unit)
  | replace (found : place e p = some (t,true)) :
      Rule P bs e (.replace p) (vals e [t]) (.value .unit)
  | write (found : e.lookup binderId = some (.handle t true)) :
      Rule P bs e (.write binderId) (vals e [t]) (.value .unit)
  | touch (found : e.lookup binderId = some (.handle t m)) :
      Rule P bs e (.touch binderId) [] (.value .unit)
  | drop : Rule P bs e (.drop t) (vals e [t]) (.value .unit)
  | call (found : P.globals n = some s) (inst : s.instantiate bs ts = some si) :
      Rule P bs e (.call n ts) (actuals e si.params) (.value si.result)
  | pointer (found : P.globals n = some s) (inst : s.instantiate bs ts = some si)
      (owned : ∀ p ∈ si.params, p.mode ≠ .shared) :
      Rule P bs e (.pointer n ts) [] (.value (Ty.fn (si.params.map Formal.ty) si.result))
  | invoke : Rule P bs e (.invoke ts r) (vals e ((Ty.fn ts r)::ts)) (.value r)
  | share (found : place e p = some (t,m)) : Rule P bs e (.share p) [] (.descriptor t)
  | reborrow (found : e.lookup binderId = some (.handle t false)) :
      Rule P bs e (.reborrow binderId) [] (.descriptor t)
  | matchOwned (distinct : p.headId ≠ p.tailId) :
      Rule P bs e (.inspect p none r) ((e,.value .datum)::armRequests e p false r) (.value r)
  | matchShared (found : e.lookup binderId = some (.handle .datum false)) (distinct : p.headId ≠ p.tailId) :
      Rule P bs e (.inspect p (some binderId) r) (armRequests e p true r) (.value r)

structure Contract (P : Program) (bs : Bounds) (e : Env) (op : Op) where
  req : List Request
  result : OperandType
  derivation : Rule P bs e op req result

/-- The constructor proof is retained for the theorem and erased by Lean
    compilation. Name, mode, bound and type lookups can independently fail. -/
def contract (P : Program) (bs : Bounds) (e : Env) : (op : Op) → Option (Contract P bs e op)
  | .literal _ => do return ⟨_,_,.literal⟩
  | .owner p cp => do
    match h : place e p with
    | some (t,_) =>
      if a : cp = t.copyable bs then return ⟨_,_,.owner h a⟩ else none
    | _ => none
  | .load id => do
    match h : e.lookup id with
    | some (.handle t _) =>
      if ok : t.copyable bs then return ⟨_,_,.load h ((copy_iff ..).mp ok)⟩ else none
    | _ => none
  | .prim _ => do return ⟨_,_,.prim⟩
  | .branch _ => do return ⟨_,_,.branch⟩
  | .bind .. => do return ⟨_,_,.bind⟩
  | .borrow _ u p none _ => do
    match h : place e p with
    | some (_,m) =>
      if ok : u = true → m = true then return ⟨_,_,.borrow h ok⟩ else none
    | _ => none
  | .borrow _ u p (some n) _ => do
    match h : place e p, sig : P.views n with
    | some (a,m),some s =>
      if mode : u = s.unique then
        if input : a = s.input then
          if ok : u = true → m = true then
            return ⟨_,_, mode ▸ Rule.via sig (input ▸ h) (mode ▸ ok)⟩
          else none
        else none
      else none
    | _,_ => none
  | .block _ => do return ⟨_,_,.block⟩
  | .sequence _ => do return ⟨_,_,.sequence⟩
  | .setRoot id => do
    match h : e.lookup id with
    | some (.owner _ true) =>
      return ⟨_,_,.setRoot h⟩
    | _ => none
  | .replace p => do
    match h : place e p with
    | some (_,true) =>
      return ⟨_,_,.replace h⟩
    | _ => none
  | .write id => do
    match h : e.lookup id with
    | some (.handle _ true) =>
      return ⟨_,_,.write h⟩
    | _ => none
  | .touch id => do
    match h : e.lookup id with
    | some (.handle _ _) =>
      return ⟨_,_,.touch h⟩
    | _ => none
  | .drop _ => do return ⟨_,_,.drop⟩
  | .call n ts => do
    match h : P.globals n with
    | some s =>
      match inst : s.instantiate bs ts with
      | none => none
      | some _ =>
        return ⟨_,_,.call h inst⟩
    | _ => none
  | .pointer n ts => do
    match h : P.globals n with
    | some s =>
      match inst : s.instantiate bs ts with
      | none => none
      | some si =>
        if owned : ∀ p ∈ si.params, p.mode ≠ .shared then return ⟨_,_,.pointer h inst owned⟩ else none
    | _ => none
  | .invoke .. => do return ⟨_,_,.invoke⟩
  | .share p => do
    match h : place e p with
    | some (_,_) =>
      return ⟨_,_,.share h⟩
    | _ => none
  | .reborrow id => do
    match h : e.lookup id with
    | some (.handle _ false) =>
      return ⟨_,_,.reborrow h⟩
    | _ => none
  | .inspect p none _ => do
    if dist : p.headId ≠ p.tailId then return ⟨_,_,.matchOwned dist⟩ else none
  | .inspect p (some id) _ => do
    if dist : p.headId ≠ p.tailId then
      match h : e.lookup id with
      | some (.handle .datum false) => return ⟨_,_,.matchShared h dist⟩
      | _ => none
    else none

theorem contract_complete {P : Program} {bs : Bounds} {e : Env} (r : Rule P bs e op req out) :
    ∃ c : Contract P bs e op, contract P bs e op = some c ∧ c.req = req ∧ c.result = out := by
  cases r <;> simp_all [contract, Option.pure_def, ← copy_iff]
  all_goals repeat' (split <;> simp_all)
  all_goals subst_vars <;> simp_all

mutual
inductive Term where | node (op : Op) (result : OperandType) (children : Forest)
inductive Forest where | nil | cons (head : Term) (tail : Forest)
end

def node (op : Op) (result : OperandType) (children : List Term) : Term :=
  .node op result (children.foldr Forest.cons .nil)

mutual
inductive Typed (P : Program) (bs : Bounds) : Env → Term → OperandType → Prop where
  | node : op.scoped bs = true → t.ty.scoped bs = true → Rule P bs e op goals t → Children P bs kids goals → Typed P bs e (.node op t kids) t
inductive Children (P : Program) (bs : Bounds) : Forest → List Request → Prop where
  | nil : Children P bs .nil []
  | cons : Typed P bs e term t → Children P bs rest qs →
      Children P bs (.cons term rest) ((e,t)::qs)
end

mutual
def check (P : Program) (bs : Bounds) (e : Env) : (tree : Term) → (expect : OperandType) →
    Option (PLift (Typed P bs e tree expect))
  | .node op written children, expect => do
    if ok : op.scoped bs = true ∧ written.ty.scoped bs = true then
      let c ← contract P bs e op
      if a : written = c.result then
        if b : expect = written then
          let ⟨sub⟩ ← checkChildren P bs children c.req
          return ⟨by rw [b]; exact Typed.node ok.1 ok.2 (by rw [a]; exact c.derivation) sub⟩
        else none
      else none
    else none
def checkChildren (P : Program) (bs : Bounds) : (children : Forest) → (qs : List Request) →
    Option (PLift (Children P bs children qs))
  | .nil, [] => some ⟨.nil⟩
  | .cons t ts, (e,k)::rest => do
    let ⟨h⟩ ← check P bs e t k
    let ⟨hs⟩ ← checkChildren P bs ts rest
    return ⟨.cons h hs⟩
  | _,_ => none
end

mutual
theorem typed_check (typed : Typed P bs e term t) :
    (check P bs e term t).isSome = true := by
  cases typed with
  | node wk out rule kids =>
    obtain ⟨c,hcheck,hreq,hout⟩ := contract_complete rule
    cases hreq
    cases hout
    obtain ⟨sub,hsub⟩ := Option.isSome_iff_exists.mp (children_check kids)
    simp [check,wk,out,hcheck,hsub]
theorem children_check (typed : Children P bs forest qs) :
    (checkChildren P bs forest qs).isSome = true := by
  cases typed with
  | nil => rfl
  | cons a b =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (typed_check a)
    obtain ⟨vs,hvs⟩ := Option.isSome_iff_exists.mp (children_check b)
    simp [checkChildren,hv,hvs]
end

def formals (ps : List Formal) : Env := ps.map fun p =>
  (p.id, match p.mode with
    | .shared => .handle p.ty false | .mutOwner => .owner p.ty true | .owned => .owner p.ty false)

def accepted (P : Program) (s : Sig) (body : Term) : Bool :=
  (check P s.vars (formals s.params) body (.value s.result)).isSome

theorem checked_body_typed (P : Program) (s : Sig) (body : Term) (ok : accepted P s body = true) :
    Typed P s.vars (formals s.params) body (.value s.result) := by
  unfold accepted at ok
  cases h : check P s.vars (formals s.params) body (.value s.result) with
  | none => simp [h] at ok
  | some certificate => exact certificate.down

structure Definition where
  label : String
  sig : Sig
  body : Term

structure Module where
  defs : List Definition
  views : List (String × ViewSig)

/-- The flow graph uses a binder's identity as its root even after lexical exit.
All locals in a function, including branch and pattern binders, must therefore
have distinct identities. Shadowing a source *spelling* is still permitted. -/
def Op.binders : Op → List Nat
  | .bind id .. | .borrow id .. => [id]
  | .inspect p .. => [p.boolId, p.numId, p.symId, p.headId, p.tailId]
  | _ => []

mutual
def Term.binders : Term → List Nat
  | .node op _ children => op.binders ++ children.binders
def Forest.binders : Forest → List Nat
  | .nil => []
  | .cons t ts => t.binders ++ ts.binders
end

def Definition.binders (d : Definition) : List Nat :=
  d.sig.params.map Formal.id ++ d.body.binders

def Module.program (m : Module) : Program where
  globals n := ((m.defs.find? (fun f => f.label == n))).map Definition.sig
  views n := m.views.lookup n

def ViewSig.valid (v : ViewSig) : Bool :=
  v.constants.all Constant.valid && v.input.scoped [] && v.output.scoped [] && decide (select v.input v.projection = some v.output)

def Module.valid (m : Module) : Bool :=
  ((m.defs.map Definition.label) ++ m.views.map Prod.fst).Nodup &&
  m.views.all (fun (_,v) => v.valid) &&
  m.defs.all (fun d => d.sig.scoped && decide d.binders.Nodup && accepted m.program d.sig d.body)

theorem validated_module (m : Module) (h : m.valid = true) (d : Definition) (mem : d ∈ m.defs) :
    Typed m.program d.sig.vars (formals d.sig.params) d.body (.value d.sig.result) := by
  simp only [Module.valid, Bool.and_eq_true, List.all_eq_true] at h
  exact checked_body_typed _ _ _ (h.2 d mem).2

theorem validated_binders (m : Module) (h : m.valid = true) (d : Definition) (mem : d ∈ m.defs) :
    d.binders.Nodup := by
  simp only [Module.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.2 d mem).1.2

theorem accepted_iff_typed (P : Program) (s : Sig) (body : Term) :
    accepted P s body = true ↔ Typed P s.vars (formals s.params) body (.value s.result) :=
  ⟨checked_body_typed P s body, typed_check⟩

#print axioms accepted_iff_typed
#print axioms validated_module
#print axioms validated_binders
#print axioms copy_iff
#print axioms copy_substitution
#print axioms checked_body_typed
end Risp.Core
