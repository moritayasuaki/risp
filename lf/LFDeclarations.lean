import LFNormalization

namespace Risp.LF
open Arity

/-- Bound variables are resolved to de Bruijn indices upstream. A transparent
theorem name is resolved only against the already checked declaration prefix.
Stored theorem bodies contain neither unresolved names nor free variables. -/
inductive ProofExpr where
  | term (value : Certificate)
  | earlier (name : String)
  | pi (domain body : ProofExpr)
  | lam (domain body : ProofExpr)
  | app (fn arg : ProofExpr)
  | ascribe (type value : ProofExpr)

def resolveProof (previous : List (String × Certificate)) : ProofExpr → Option Certificate
  | .term t => some t
  | .earlier n => previous.lookup n
  | .pi a b => return .pi (← resolveProof previous a) (← resolveProof previous b)
  | .lam a b => return .lam (← resolveProof previous a) (← resolveProof previous b)
  | .app f x => return .app (← resolveProof previous f) (← resolveProof previous x)
  | .ascribe a e => return .ascribe (← resolveProof previous a) (← resolveProof previous e)

namespace ProofExpr
def var (i : Nat) : ProofExpr := .term (.var i)
def family (n : String) : ProofExpr := .term (.family n)
def rule (n : String) : ProofExpr := .term (.rule n)
def word (n : UInt32) : ProofExpr := .term (.word n)
def core (n : String) : ProofExpr := .term (.core n)
def byRun (n : String) (i : UInt32) (k : Nat) : ProofExpr := .term (.byRun n i k)
end ProofExpr

inductive KindExpr where
  | type
  | pi (domain : ProofExpr) (range : KindExpr)

inductive Decl where
  | family (name : String) (kind : KindExpr)
  | rule (name : String) (type : ProofExpr)
  | theoremDef (name : String) (type proof : ProofExpr)

inductive GoodKind (s : Signature) : List Term → Term → Prop where
  | type : GoodKind s Γ .universe
  | pi : HasType s Γ a .universe → GoodKind s (a::Γ) k → GoodKind s Γ (.pi a k)

def checkKind (previous : List (String × Certificate)) (s : Signature) (budget : Nat) : (Γ : List Term) → KindExpr →
    Option { k : Term // GoodKind s Γ k }
  | _, .type => some ⟨.universe,.type⟩
  | Γ, .pi domain range => do
    let resolved ← resolveProof previous domain
    let a ← certify s budget Γ resolved .universe
    let k ← checkKind previous s budget (a.val::Γ) range
    pure ⟨.pi a.val k.val,.pi a.property.1 k.property⟩

def freshName (s : Signature) (n : String) :=
  (s.kinds n).isNone && (s.rules n).isNone

def familyHead : Term → Option String
  | .family n => some n
  | .app f _ => familyHead f
  | _ => none

def ruleTarget : Term → Option String
  | .pi _ body => ruleTarget body
  | t => familyHead t

def permittedRule (s : Signature) (ty : Term) := (ruleTarget ty).any fun name =>
  (s.kinds name).isSome && (builtinKind name).isNone

structure OrderedSignature where
  sig : Signature
  /-- Ordered closed bodies; the resolver expands these in subsequent certificates. -/
  transparent : List (String × Certificate)

def insertKind (s : Signature) (name : String) (k : Term) : Signature :=
  {s with kinds := fun f => if f = name then some k else s.kinds f}

def insertRule (s : Signature) (name : String) (ty : Term) : Signature :=
  {s with rules := fun r => if r = name then some ty else s.rules r}

inductive Extension (budget : Nat) (old : OrderedSignature) : Decl → OrderedSignature → Prop where
  | family : freshName old.sig n → (old.transparent.lookup n).isNone →
      (checked : {k : Term // GoodKind old.sig [] k}) →
      checkKind old.transparent old.sig budget [] kind = some checked →
      Extension budget old (.family n kind) ⟨insertKind old.sig n checked.val,old.transparent⟩
  | rule : freshName old.sig n → (old.transparent.lookup n).isNone →
      resolveProof old.transparent anno = some annotation →
      (a : {t : Term // HasType old.sig [] t .universe ∧ Typed [] t .base}) →
      certify old.sig budget [] annotation .universe = some a → permittedRule old.sig a.val →
      Extension budget old (.rule n anno) ⟨insertRule old.sig n a.val,old.transparent⟩
  | theoremDef : freshName old.sig n → (old.transparent.lookup n).isNone →
      resolveProof old.transparent anno = some annotation →
      resolveProof old.transparent proof = some body →
      (a : {t : Term // HasType old.sig [] t .universe ∧ Typed [] t .base}) →
      certify old.sig budget [] annotation .universe = some a →
      (certify old.sig budget [] body a.val).isSome →
      Extension budget old (.theoremDef n anno proof) ⟨old.sig,(n,.ascribe annotation body)::old.transparent⟩

private def ensureFresh (old : OrderedSignature) (n : String) :
    Option (PLift (freshName old.sig n ∧ (old.transparent.lookup n).isNone)) :=
  if yes : freshName old.sig n ∧ (old.transparent.lookup n).isNone then some ⟨yes⟩ else none

def acceptDecl (budget : Nat) (old : OrderedSignature) : (decl : Decl) →
    Option {next : OrderedSignature // Extension budget old decl next}
  | .family n kind => do
    let h ← ensureFresh old n
    let k ← (checkKind old.transparent old.sig budget [] kind).attach
    return ⟨_,.family h.down.1 h.down.2 k.val k.property⟩
  | .rule n anno => do
    let h ← ensureFresh old n
    let annotation ← (resolveProof old.transparent anno).attach
    let a ← (certify old.sig budget [] annotation.val .universe).attach
    if target : permittedRule old.sig a.val.val then
      return ⟨_, .rule h.down.1 h.down.2 annotation.property a.val a.property target⟩
    else none
  | .theoremDef n anno proof => do
    let h ← ensureFresh old n
    let annotation ← (resolveProof old.transparent anno).attach
    let body ← (resolveProof old.transparent proof).attach
    let a ← (certify old.sig budget [] annotation.val .universe).attach
    if typed : (certify old.sig budget [] body.val a.val.val).isSome then
      return ⟨_,.theoremDef h.down.1 h.down.2 annotation.property body.property a.val a.property typed⟩
    else none

inductive Ordered (budget : Nat) : OrderedSignature → List Decl → OrderedSignature → Prop where
  | empty : Ordered budget s [] s
  | cons : Extension budget s d t → Ordered budget t ds u → Ordered budget s (d::ds) u

def checkDecls (budget : Nat) : (s : OrderedSignature) → (ds : List Decl) →
    Option {next : OrderedSignature // Ordered budget s ds next}
  | s, [] => some ⟨s,.empty⟩
  | s, d::ds => do
    let t ← acceptDecl budget s d
    let u ← checkDecls budget t.val ds
    return ⟨u.val,.cons t.property u.property⟩

theorem ordered_sound {s : OrderedSignature} (ok : (checkDecls budget s ds).isSome) :
    ∃ next, Ordered budget s ds next := by
  cases h : checkDecls budget s ds with
  | none => simp [h] at ok
  | some next => exact ⟨_, next.property⟩

theorem execution_unchanged (checked : Ordered k initial declarations final) :
    final.sig.eligible = initial.sig.eligible ∧ final.sig.replay = initial.sig.replay := by
  induction checked with
  | empty => exact ⟨rfl,rfl⟩
  | cons extension _ ih => cases extension <;> exact ih

/-- For each accepted theorem with a concrete Returns annotation, semantic
soundness is relative to a model of precisely the earlier declaration prefix. -/
theorem ordered_return (checked : Extension k old (.theoremDef name anno proof) next)
    (resolved : resolveProof old.transparent anno = some annotation)
    (goal : {t : Term // HasType old.sig [] t .universe ∧ Typed [] t .base})
    (goalOK : certify old.sig k [] annotation .universe = some goal)
    (states : goal.val = returnsTy (.core f) (.word n) (.word m))
    (model : Semantics.Model old.sig observation)
    (replayOK : ∀ g i fuel o, old.sig.replay g i fuel = some o → observation g i o) :
    observation f n m := by
  cases checked with
  | theoremDef _ _ resolved' _ a certified ok =>
    cases resolved.symm.trans resolved'
    cases goalOK.symm.trans certified
    obtain ⟨⟨term,typed,_⟩,_⟩ := Option.isSome_iff_exists.mp ok
    rw [states] at typed
    exact model.returns.mp (Semantics.fundamental model replayOK typed
      (Semantics.fits_empty model.toProducts Term.var))

#print axioms ordered_return
#print axioms execution_unchanged
#print axioms ordered_sound
end Risp.LF
