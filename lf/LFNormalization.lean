import LFConversion

/-! Weak normalization for λΠ terms equipped with their simple arity
derivations. Dependent arguments are retained in the normalized syntax.
Global constants are neutral; transparent definitions enter the term expanded.
Conversion is β only, including reduction under binders. -/
namespace Risp.LF.Arity
open Risp.LF Risp.LF.Semantics

inductive Simple where
  | base
  | arr (input output : Simple)
  deriving DecidableEq, Repr

inductive Atomic : Term → Prop where
  | family : Atomic (.family n)
  | rule : Atomic (.rule n)
  | word : Atomic (.word n)
  | core : Atomic (.core f)
  | evidence : Atomic (.evidence f n m k)
  | universe : Atomic .universe

inductive Typed : List Simple → Term → Simple → Prop where
  | var : g[i]? = some a → Typed g (.var i) a
  | constant : Atomic c → Typed g c a
  | app : Typed g f (.arr a b) → Typed g x a → Typed g (.app f x) b
  | lam : Typed (a::g) body b → Typed g (.lam body) (.arr a b)
  | pi : Typed g a .base → Typed (binder::g) b .base → Typed g (.pi a b) .base

inductive Neutral : Term → Prop where
  | var (i) : Neutral (.var i)
  | constant : Atomic c → Neutral c
  | app : Neutral f → Normal x → Neutral (.app f x)

theorem atomic_rename (ok : Atomic c) : rename ρ c = c := by cases ok <;> rfl
theorem atomic_subst (ok : Atomic c) : subst σ c = c := by cases ok <;> rfl

theorem neutral_normal (ok : Neutral t) : Normal t := by
  induction ok with
  | var => exact .var
  | constant c => cases c <;> constructor
  | app f x ih =>
    refine .app ih ?_ x
    intro b h; cases h; cases f with | constant k => cases k

theorem renaming_normal (h : Normal t) (ρ : Ren) : Normal (rename ρ t) := by
  induction h generalizing ρ with
  | pi _ _ a b => exact .pi (a ρ) (b (liftRen ρ))
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | @app f x _ notLam arg fnorm xnorm =>
    refine .app (fnorm ρ) ?_ (xnorm ρ)
    intro b eq
    cases f <;> simp_all [rename]
  | _ => constructor

theorem renaming_neutral (h : Neutral t) (ρ : Ren) : Neutral (rename ρ t) := by
  induction h with
  | var => exact .var _
  | constant c => rw [atomic_rename c]; exact .constant c
  | app _ x f => exact .app f (renaming_normal x ρ)

theorem rename_as_subst (t : Term) (ρ : Ren) :
    rename ρ t = subst (Term.var ∘ ρ) t := by
  rw [← subst_id (rename ρ t), subst_rename]

theorem renaming_conv (h : Conv a b) (ρ : Ren) : Conv (rename ρ a) (rename ρ b) := by
  simpa only [rename_as_subst] using substitution_preserves_conversion h (Term.var ∘ ρ)

def HasNormal (t : Term) := ∃ n, Conv t n ∧ Normal n

def Computes : Simple → Term → Prop
  | .base,t => HasNormal t
  | .arr a b,t => HasNormal t ∧ ∀ ρ u, Computes a u → Computes b (.app (rename ρ t) u)

theorem computes_nf {a : Simple} (ok : Computes a t) : HasNormal t := by
  cases a with
  | base => exact ok
  | arr => exact ok.1

theorem computes_conv (a : Simple) (eq : Conv t u) (ok : Computes a t) : Computes a u := by
  have normable := fun (nf : HasNormal t) =>
    let ⟨v,c,n⟩ := nf
    show HasNormal u from ⟨v,.trans (.sym eq) c,n⟩
  induction a generalizing t u with
  | base => exact normable ok
  | arr a b _ ih =>
    refine ⟨normable ok.1, ?_⟩
    intro ρ x hx
    exact ih (.app (renaming_conv eq ρ) (.refl _)) (ok.2 ρ x hx)
      (fun hn => by
        obtain ⟨v,c,n⟩ := hn
        exact ⟨v,.trans (.app (.sym (renaming_conv eq ρ)) (.refl x)) c,n⟩)

theorem neutral_computes (a : Simple) (h : Neutral t) : Computes a t := by
  induction a generalizing t with
  | base => exact ⟨_,.refl _, neutral_normal h⟩
  | arr a b _ ih =>
    refine ⟨⟨_,.refl _, neutral_normal h⟩, ?_⟩
    intro ρ x comp
    obtain ⟨v,cv,nv⟩ := computes_nf comp
    exact computes_conv b (.app (.refl _) (.sym cv)) (ih (.app (renaming_neutral h ρ) nv))

private theorem rename_id (t : Term) : rename id t = t := by
  rw [rename_as_subst]; exact subst_id t

theorem rename_computes (a : Simple) (h : Computes a t) (ρ : Ren) : Computes a (rename ρ t) := by
  obtain ⟨v,eq,norm⟩ := computes_nf h
  have nf : HasNormal (rename ρ t) := ⟨_,renaming_conv eq ρ, renaming_normal norm ρ⟩
  cases a with
  | base => exact nf
  | arr =>
    refine ⟨nf, ?_⟩
    intro δ x comp
    simpa only [rename_comp] using h.2 (δ ∘ ρ) x comp

def Valid (g : List Simple) (σ : Sub) := ∀ i a, g[i]? = some a → Computes a (σ i)

private theorem cons_valid (tail : Valid g σ) (xok : Computes a x) :
    Valid (a::g) (extend σ x) := by
  intro i ty h
  cases i with
  | zero => simp at h; subst ty; exact xok
  | succ i => exact tail i ty (by simpa using h)

private theorem lift_valid (env : Valid g σ) : Valid (a::g) (liftSub σ) :=
  cons_valid (σ := rename Nat.succ ∘ σ) (fun i ty h => rename_computes ty (env i ty h) Nat.succ)
    (neutral_computes a (.var 0))

theorem fundamental (typed : Typed g t a) (env : Valid g σ) : Computes a (subst σ t) := by
  induction typed generalizing σ with
  | var h => exact env _ _ h
  | constant h => rw [atomic_subst h]; exact neutral_computes _ (.constant h)
  | app _ _ fn arg =>
    have rr := (fn env).2 id _ (arg env)
    simpa only [rename_id, subst] using rr
  | pi _ _ left right =>
    obtain ⟨l,cl,nl⟩ := computes_nf (left env)
    obtain ⟨r,cr,nr⟩ := computes_nf (right (lift_valid env))
    exact ⟨_, .pi cl cr, .pi nl nr⟩
  | @lam a g body b _ ih =>
    obtain ⟨nf,cv,n⟩ := computes_nf (ih (lift_valid env))
    refine ⟨⟨_,.lam cv,.lam n⟩, ?_⟩
    intro ρ x cx
    let σ' : Sub := rename ρ ∘ σ
    have env' : Valid g σ' := fun i ty h => rename_computes _ (env i ty h) ρ
    have bodyOk := ih (cons_valid env' cx)
    apply computes_conv b (.sym (Conv.beta (b := rename (liftRen ρ) (subst (liftSub σ) body)) (a := x)))
    have commute : (rename (liftRen ρ) ∘ liftSub σ) = liftSub σ' := by
      funext i
      cases i with
      | zero => rfl
      | succ n => simp only [Function.comp_apply,liftSub,σ',rename_comp]; rfl
    rwa [rename_subst, commute, instantiate_under]

theorem weak_normalization (typed : Typed g t a) : ∃ nf, Conv t nf ∧ Normal nf := by
  have env : Valid g Term.var := fun i ty _ => neutral_computes ty (.var i)
  simpa only [HasNormal, subst_id] using computes_nf (fundamental typed env)

theorem normalization (typed : Typed g t a) :
    ∃ k, Normal (Conversion.iterate k t) ∧
      ∀ u, Conv t u → Normal u → u = Conversion.iterate k t := by
  obtain ⟨n,c,nf⟩ := weak_normalization typed
  obtain ⟨k,found⟩ := Conversion.iterate_reaches c nf
  refine ⟨k,found ▸ nf,?_⟩
  intro u cu nu
  rw [found]
  exact Conversion.normal_unique nu nf (.trans (.sym cu) c)

/-- The dependency of a family is in its indices. Its arity as an LF type
is atomic, whereas a written dependent product contributes one arrow. -/
def shape : Term → Simple
  | .pi a b => .arr (shape a) (shape b)
  | _ => .base

structure ArityJudgment (ctx : List Simple) where
  term : Term
  arity : Simple
  typed : Typed ctx term arity

def inferArity (s : Signature) : (ctx : List Simple) → Certificate → Option (ArityJudgment ctx)
  | g, .var i => match h : g[i]? with
    | some a => some ⟨.var i,a,.var h⟩
    | none => none
  | _, .family f => do
    let k ← s.kinds f
    return ⟨.family f,shape k,.constant .family⟩
  | _, .rule r => do
    let a ← s.rules r
    return ⟨.rule r,shape a,.constant .rule⟩
  | _, .word n => some ⟨.word n,.base,.constant .word⟩
  | _, .core f => some ⟨.core f,.base,.constant .core⟩
  | _, .byRun f n k => do
    let m ← s.replay f n k
    return ⟨.evidence f n m k,.base,.constant .evidence⟩
  | g, .pi a b => do
    let A ← inferArity s g a
    let B ← inferArity s (shape A.term::g) b
    if l : A.arity = .base then
      if r : B.arity = .base then
        return ⟨.pi A.term B.term,.base,.pi (l ▸ A.typed) (r ▸ B.typed)⟩
      else none
    else none
  | g, .lam a body => do
    let A ← inferArity s g a
    guard (A.arity = .base)
    let b ← inferArity s (shape A.term::g) body
    return ⟨.lam b.term,.arr (shape A.term) b.arity,.lam b.typed⟩
  | g, .app f x => do
    let F ← inferArity s g f
    let X ← inferArity s g x
    match h : F.arity with
    | .base => none
    | .arr a b =>
      if same : X.arity = a then
        return ⟨.app F.term X.term,b,.app (h ▸ F.typed) (same ▸ X.typed)⟩
      else none
  | g, .ascribe a e => do
    let A ← inferArity s g a
    let E ← inferArity s g e
    guard (A.arity = .base ∧ E.arity = shape A.term)
    return E

/-- Both validations must cover precisely the same raw term in the same context.
Successful certificates carry a dependent derivation and a normalization proof. -/
def certify (s : Signature) (budget : Nat) (ctx : List Term) (input : Certificate) (goal : Term) :
    Option {t : Term // HasType s ctx t goal ∧ Typed (ctx.map shape) t (shape goal)} := do
  let result ← checkWith Conversion.parallelNormalize s budget ctx input goal
  let erased ← inferArity s (ctx.map shape) input
  if h : erased.term = result.val ∧ erased.arity = shape goal then
    return ⟨result.val,result.property,h.1 ▸ h.2 ▸ erased.typed⟩
  else none

theorem certified_normalizes (result : {t : Term // HasType s ctx t goal ∧ Typed (ctx.map shape) t (shape goal)})
    (_ : certify s budget ctx input goal = some result) :
    ∃ k, Normal (Conversion.iterate k result.val) ∧
      ∀ u, Conv result.val u → Normal u → u = Conversion.iterate k result.val :=
  normalization result.property.2

theorem conversion_decides (left : Typed g t a) (right : Typed h u b) :
    ∃ k, ∀ extra, (conversionFrom Conversion.parallelNormalize (k+extra) t u).isSome ↔ Conv t u := by
  obtain ⟨l,nl,_⟩ := normalization left
  obtain ⟨r,nr,_⟩ := normalization right
  refine ⟨l+r,fun extra => Conversion.comparison_exact ?_ ?_⟩
  · simpa only [Nat.add_assoc] using Conversion.sufficient_budget nl (r+extra)
  · simpa only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using Conversion.sufficient_budget nr (l+extra)

#print axioms conversion_decides
#print axioms certified_normalizes
#print axioms normalization
#print axioms weak_normalization
end Risp.LF.Arity
