import Replay

/-! Resolved names in λΠ, conversion of indices, and the replay side condition.
Bound variables are de Bruijn indices. Family indices use ordinary application.
Constants have separate constructors so weakening cannot capture a rule, a
resolved executable identity, or checked opaque evidence. -/
namespace Risp.LF

inductive Term where
  | var (index : Nat)
  | family (name : String)
  | rule (name : String)
  | word (n : UInt32)
  | core (name : String)
  | evidence (name : String) (input output : UInt32) (bound : Nat)
  | universe
  | pi (domain body : Term)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving Repr, DecidableEq, Inhabited

abbrev Ren := Nat → Nat
def liftRen (ρ : Ren) : Ren
  | 0 => 0
  | n+1 => ρ n + 1

def rename (ρ : Ren) : Term → Term
  | .var n => .var (ρ n)
  | .pi a b => .pi (rename ρ a) (rename (liftRen ρ) b)
  | .lam b => .lam (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | t => t

abbrev Sub := Nat → Term
def liftSub (σ : Sub) : Sub
  | 0 => .var 0
  | n+1 => rename Nat.succ (σ n)

def subst (σ : Sub) : Term → Term
  | .var n => σ n
  | .pi a b => .pi (subst σ a) (subst (liftSub σ) b)
  | .lam b => .lam (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)
  | t => t

def single (t : Term) : Sub
  | 0 => t
  | n+1 => .var n

theorem rename_comp (t : Term) (f g : Ren) :
    rename f (rename g t) = rename (f ∘ g) t := by
  induction t generalizing f g <;> simp_all [rename]
  all_goals
    congr 1
    funext x
    cases x <;> rfl

theorem subst_rename (t : Term) (σ : Sub) (ρ : Ren) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  induction t generalizing σ ρ <;> simp_all [rename, subst]
  all_goals
    congr 1
    funext x
    cases x <;> rfl

theorem rename_subst (t : Term) (ρ : Ren) (σ : Sub) :
    rename ρ (subst σ t) = subst (rename ρ ∘ σ) t := by
  induction t generalizing σ ρ <;> simp_all [rename, subst]
  all_goals
    congr 1
    funext x
    cases x with
    | zero => rfl
    | succ x => simp only [Function.comp_apply, liftSub, rename_comp]; rfl

theorem subst_comp (t : Term) (σ τ : Sub) :
    subst σ (subst τ t) = subst (subst σ ∘ τ) t := by
  induction t generalizing σ τ <;> simp_all [subst]
  all_goals
    congr 1
    funext x
    cases x with
    | zero => rfl
    | succ x => simp only [Function.comp_apply, liftSub, subst_rename, rename_subst]; rfl

/-- β conversion uses capture-avoiding replacement and is closed under every binder. -/
inductive Conv : Term → Term → Prop where
  | refl (t) : Conv t t
  | sym : Conv a b → Conv b a
  | trans : Conv a b → Conv b c → Conv a c
  | app : Conv a b → Conv c d → Conv (.app a c) (.app b d)
  | pi : Conv a b → Conv c d → Conv (.pi a c) (.pi b d)
  | lam : Conv a b → Conv (.lam a) (.lam b)
  | beta : Conv (.app (.lam b) a) (subst (single a) b)

inductive Normal : Term → Prop where
  | var : Normal (.var n)
  | family : Normal (.family n)
  | rule : Normal (.rule n)
  | word : Normal (.word n)
  | core : Normal (.core n)
  | evidence : Normal (.evidence f n m k)
  | universe : Normal .universe
  | pi : Normal a → Normal b → Normal (.pi a b)
  | lam : Normal b → Normal (.lam b)
  | app : Normal f → (∀ b, f ≠ .lam b) → Normal a → Normal (.app f a)

def asLambda : Term → Option Term
  | .lam b => some b
  | _ => none

private theorem asLambda_some (t : Term) (h : asLambda t = some b) : t = .lam b := by
  cases t <;> simp_all [asLambda]

/-- The implementation budget bounds this checker without modifying object-language
fuel. Each returned normal form carries both the conversion and normality proofs. -/
def normalize : (budget : Nat) → (t : Term) → Option {u : Term // Conv t u ∧ Normal u}
  | 0, _ => none
  | k+1, .pi a b => do
    let x ← normalize k a
    let y ← normalize k b
    pure ⟨_, .pi x.property.1 y.property.1, .pi x.property.2 y.property.2⟩
  | k+1, .lam b => do
    let x ← normalize k b
    pure ⟨_, .lam x.property.1, .lam x.property.2⟩
  | k+1, .app f a => do
    let x ← normalize k f
    let y ← normalize k a
    match h : asLambda x.val with
    | some body =>
      let r ← normalize k (subst (single y.val) body)
      have eq := asLambda_some _ h
      have step : Conv (.app x.val y.val) (subst (single y.val) body) := eq ▸ Conv.beta
      pure ⟨_, .trans (.app x.property.1 y.property.1) (.trans step r.property.1), r.property.2⟩
    | none =>
      have neutral : ∀ b, x.val ≠ .lam b := by
        intro b eq
        simp [eq, asLambda] at h
      pure ⟨_, .app x.property.1 y.property.1, .app x.property.2 neutral y.property.2⟩
  | _+1, .universe => some ⟨_, .refl _, .universe⟩
  | _+1, .var _ => some ⟨_, .refl _, .var⟩
  | _+1, .family _ => some ⟨_, .refl _, .family⟩
  | _+1, .rule _ => some ⟨_, .refl _, .rule⟩
  | _+1, .word _ => some ⟨_, .refl _, .word⟩
  | _+1, .core _ => some ⟨_, .refl _, .core⟩
  | _+1, .evidence .. => some ⟨_, .refl _, .evidence⟩

def convert (k : Nat) (a b : Term) : Option Bool := do
  let x ← normalize k a
  let y ← normalize k b
  pure (decide (x.val = y.val))

theorem conversion_sound {k a b} (ok : convert k a b = some true) : Conv a b := by
  unfold convert at ok
  cases x : normalize k a with
  | none => simp [x] at ok
  | some l =>
    cases y : normalize k b with
    | none => simp [x,y] at ok
    | some r =>
      have eq : l.val = r.val := by simpa [x,y] using ok
      exact .trans (eq ▸ l.property.1) (.sym r.property.1)

#print axioms subst_comp
#print axioms conversion_sound
end Risp.LF

namespace Risp.LF

def wordTy := Term.family "Word"
def fnTy := Term.family "WordFn"
def returnsTy (f n m : Term) := Term.app (.app (.app (.family "Returns") f) n) m

structure Signature where
  kinds : String → Option Term
  rules : String → Option Term
  eligible : String → Bool
  replay : String → UInt32 → Nat → Option UInt32

/-- Extrinsic derivations for resolved λΠ terms. Transparent earlier definitions
are expanded before certification. Declaration order forbids recursive expansion. -/
inductive HasType (sig : Signature) : List Term → Term → Term → Prop where
  | var (h : Γ[i]? = some a) : HasType sig Γ (.var i) (rename (fun n => n+i+1) a)
  | family (h : sig.kinds f = some k) : HasType sig Γ (.family f) k
  | rule (h : sig.rules r = some a) : HasType sig Γ (.rule r) a
  | word : HasType sig Γ (.word n) wordTy
  | core (ok : sig.eligible f = true) : HasType sig Γ (.core f) fnTy
  | evidence (ok : sig.eligible f = true) (run : sig.replay f n k = some m) :
      HasType sig Γ (.evidence f n m k) (returnsTy (.core f) (.word n) (.word m))
  | pi (domain : HasType sig Γ a .universe) (range : HasType sig (a::Γ) b .universe) :
      HasType sig Γ (.pi a b) .universe
  | lam (domain : HasType sig Γ a .universe) (body : HasType sig (a::Γ) e b) :
      HasType sig Γ (.lam e) (.pi a b)
  | app (callee : HasType sig Γ f (.pi a b)) (argument : HasType sig Γ x a) :
      HasType sig Γ (.app f x) (subst (single x) b)
  | cast (typed : HasType sig Γ e a) (eq : Conv a b) : HasType sig Γ e b

/-- Certificate form of a proof. Lambda domains and ascriptions carry explicit
types so a standalone checker can synthesize every subterm's type. -/
inductive Certificate where
  | var (index : Nat)
  | family (name : String)
  | rule (name : String)
  | word (n : UInt32)
  | core (name : String)
  | byRun (name : String) (input : UInt32) (k : Nat)
  | pi (domain body : Certificate)
  | lam (domain body : Certificate)
  | app (fn arg : Certificate)
  | ascribe (type value : Certificate)
  deriving Repr

structure Judgment (s : Signature) (ctx : List Term) where
  value : Term
  type : Term
  derivation : HasType s ctx value type

def conversionProof (budget : Nat) (a b : Term) : Option (PLift (Conv a b)) :=
  if ok : convert budget a b = some true then some ⟨conversion_sound ok⟩ else none

abbrev Normalizer := (budget : Nat) → (t : Term) → Option {u : Term // Conv t u ∧ Normal u}

def conversionFrom (norm : Normalizer) (budget : Nat) (a b : Term) : Option (PLift (Conv a b)) := do
  let l ← norm budget a
  let r ← norm budget b
  if h : l.val = r.val then
    pure ⟨.trans (h ▸ l.property.1) (.sym r.property.1)⟩
  else none

def inferWith (norm : Normalizer) (s : Signature) (budget : Nat) :
    (ctx : List Term) → Certificate → Option (Judgment s ctx)
  | Γ, .var i => match h : Γ[i]? with
    | some _ => some ⟨_, _, .var h⟩
    | none => none
  | _, .family f => match h : s.kinds f with
    | some _ => some ⟨_, _, .family h⟩
    | none => none
  | _, .rule r => match h : s.rules r with
    | some _ => some ⟨_, _, .rule h⟩
    | none => none
  | _, .word n => some ⟨.word n,_,.word⟩
  | _, .core f => if h : s.eligible f then some ⟨_,_,.core h⟩ else none
  | _, .byRun f n k =>
    if ok : s.eligible f then
      match h : s.replay f n k with
      | some m => some ⟨.evidence f n m k,_,.evidence ok h⟩
      | none => none
    else none
  | Γ, .pi a b => do
    let A ← inferWith norm s budget Γ a
    let eq ← conversionFrom norm budget A.type .universe
    let B ← inferWith norm s budget (A.value::Γ) b
    let eq' ← conversionFrom norm budget B.type .universe
    pure ⟨_, _, .pi (.cast A.derivation eq.down) (.cast B.derivation eq'.down)⟩
  | Γ, .lam a body => do
    let A ← inferWith norm s budget Γ a
    let eq ← conversionFrom norm budget A.type .universe
    let e ← inferWith norm s budget (A.value::Γ) body
    pure ⟨_, _, .lam (.cast A.derivation eq.down) e.derivation⟩
  | Γ, .app f x => do
    let F ← inferWith norm s budget Γ f
    let X ← inferWith norm s budget Γ x
    let nf ← norm budget F.type
    match h : nf.val with
    | .pi a b =>
      let eq ← conversionFrom norm budget X.type a
      let typed := HasType.app (.cast F.derivation (h ▸ nf.property.1)) (.cast X.derivation eq.down)
      pure ⟨_,_,typed⟩
    | _ => none
  | Γ, .ascribe a e => do
    let A ← inferWith norm s budget Γ a
    let _ ← conversionFrom norm budget A.type .universe
    let E ← inferWith norm s budget Γ e
    let eq ← conversionFrom norm budget E.type A.value
    pure ⟨_,_,.cast E.derivation eq.down⟩

def checkWith (norm : Normalizer) (s : Signature) (budget : Nat) (ctx : List Term) (term : Certificate) (goal : Term) :
    Option {t : Term // HasType s ctx t goal} := do
  let witness ← inferWith norm s budget ctx term
  let eq ← conversionFrom norm budget witness.type goal
  pure ⟨_,.cast witness.derivation eq.down⟩

def infer := inferWith normalize
def check := checkWith normalize

theorem certificate_sound (ok : (check s k ctx input goal).isSome) :
    ∃ t, HasType s ctx t goal := by
  cases h : check s k ctx input goal with
  | none => simp [h] at ok
  | some witness => exact ⟨_,witness.property⟩

def builtinKind : String → Option Term
  | "Word" | "WordFn" | "FileWriter" | "WriterFactory" | "WriteTarget" | "WriteExpr" => some .universe
  | "WritesFile" => some (.pi (.family "WriteTarget")
      (.pi (.family "WriteExpr") (.pi (.family "WriteExpr") .universe)))
  | "WritesText" => some (.pi (.family "FileWriter") .universe)
  | "LogsThenWritesCaptured" => some (.pi (.family "WriterFactory") .universe)
  | "Returns" | "WordAffine" => some (.pi fnTy (.pi wordTy (.pi wordTy .universe)))
  | _ => none

open Risp.Replay in
def wordReplay (module : Scalar.Module) (f : String) (n : UInt32) (k : Nat) : Option UInt32 :=
  match bounded (Scalar.rule module) k (Scalar.publicRequest f n) with
  | .ok (.word m,[]) => some m
  | _ => none

open Risp.Replay in
theorem wordReplay_sound (ok : wordReplay module f n k = some m) :
    Steps (Scalar.rule module) (Scalar.rule module (Scalar.publicRequest f n),[])
      (.done (.word m,[]),[]) := by
  apply Scalar.byRun_returns module f n m k
  unfold wordReplay at ok
  split at ok <;> simp_all

#print axioms certificate_sound
#print axioms wordReplay_sound
end Risp.LF
