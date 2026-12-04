import LogicalFramework

/-! Realizability semantics for the §23 object theory. Semantic substitutions
instantiate de Bruijn variables by LF terms. Π interprets a realizable function
by its behavior on every realizer of its domain. Opaque proof constants carry
their original identity even when their interpretations establish the same fact. -/
namespace Risp.LF.Semantics
open Risp.LF

def extend (σ : Sub) (x : Term) : Sub
  | 0 => x
  | n+1 => σ n

theorem subst_id (t : Term) : subst Term.var t = t := by
  have lift : liftSub Term.var = Term.var := by funext i; cases i <;> rfl
  induction t <;> simp_all [subst]

theorem instantiate_under (σ : Sub) (x t : Term) :
    subst (single x) (subst (liftSub σ) t) = subst (extend σ x) t := by
  rw [subst_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp_apply, liftSub, subst_rename, extend]
    exact subst_id _

theorem instantiate_after (σ : Sub) (x t : Term) :
    subst σ (subst (single x) t) = subst (extend σ (subst σ x)) t := by
  rw [subst_comp]
  congr 1
  funext i; cases i <;> rfl

theorem substitution_preserves_conversion (h : Conv a b) (σ : Sub) :
    Conv (subst σ a) (subst σ b) := by
  induction h generalizing σ with
  | refl => exact .refl _
  | sym _ ih => exact .sym (ih σ)
  | trans _ _ ih jh => exact .trans (ih σ) (jh σ)
  | app _ _ ih jh => exact .app (ih σ) (jh σ)
  | pi _ _ ih jh => exact .pi (ih σ) (jh (liftSub σ))
  | lam _ ih => exact .lam (ih (liftSub σ))
  | beta =>
    simp only [subst, instantiate_after]
    rw [← instantiate_under]
    exact .beta

/-- LF model of dependent products and conversion. These are the independent
semantic clauses for application, type codes, and equality of realizers.
There is no typing-derivation or checker-acceptance premise in these fields. -/
structure Products where
  member : Term → Term → Prop
  conversion : Conv A B → Conv t u → (member A t ↔ member B u)
  pi : member (.pi A B) f ↔ ∀ x, member A x →
    member (subst (single x) B) (.app f x)
  formation : member .universe A →
    (∀ x, member A x → member .universe (subst (single x) B)) →
      member .universe (.pi A B)

def Fits (M : Products) (Γ : List Term) (σ : Sub) :=
  ∀ i A, Γ[i]? = some A →
    M.member (subst σ (rename (fun n => n + (i+1)) A)) (σ i)

theorem fits_empty (M : Products) (σ : Sub) : Fits M [] σ := by
  intro i A h; simp at h

theorem fits_extend {M : Products} (env : Fits M Γ σ) (hx : M.member (subst σ A) x) :
    Fits M (A::Γ) (extend σ x) := by
  intro i T hit
  cases i with
  | zero =>
    simp at hit
    subst T
    rwa [subst_rename]
  | succ i =>
    simp at hit
    rw [subst_rename]
    have ok := env i T hit
    rw [subst_rename] at ok
    exact ok

abbrev Observation := String → UInt32 → UInt32 → Prop

/-- Interpretation of the ordered declaration signature. User families and
opaque rules must receive interpretations satisfying their declarations.
The three builtin families have fixed meanings. Index and evidence identity
remain syntactic in the conversion relation. -/
structure Model (sig : Signature) (run : Observation) extends Products where
  family_ok : ∀ f k, sig.kinds f = some k → ∀ σ, member (subst σ k) (.family f)
  rule_ok : ∀ r A, sig.rules r = some A → ∀ σ, member (subst σ A) (.rule r)
  words : member wordTy t ↔ ∃ n, Conv t (.word n)
  functions : member fnTy t ↔ ∃ f, sig.eligible f = true ∧ Conv t (.core f)
  returns : member (returnsTy (.core f) (.word n) (.word m)) proof ↔ run f n m

theorem fundamental {sig : Signature} {run : Observation} (M : Model sig run)
    (replayOK : ∀ f n k m, sig.replay f n k = some m → run f n m)
    (typed : HasType sig Γ e A) (env : Fits M.toProducts Γ σ) :
    M.member (subst σ A) (subst σ e) := by
  induction typed generalizing σ with
  | var h => exact env _ _ h
  | family h => exact M.family_ok _ _ h σ
  | rule h => exact M.rule_ok _ _ h σ
  | word => exact M.words.mpr ⟨_, .refl _⟩
  | core ok => exact M.functions.mpr ⟨_, ok, .refl _⟩
  | evidence _ hit => exact M.returns.mpr (replayOK _ _ _ _ hit)
  | pi _ _ domain codomain =>
    apply M.formation (domain env)
    intro x hx
    rw [instantiate_under]
    exact codomain (fits_extend env hx)
  | lam _ _ _ body =>
    apply M.pi.mpr
    intro x hx
    rw [instantiate_under]
    have ok := body (fits_extend env hx)
    apply (M.conversion (.refl _) (.sym (.beta))).mp
    simpa only [instantiate_under] using ok
  | app _ _ ihf ihx =>
    have out := M.pi.mp (ihf env) _ (ihx env)
    rw [instantiate_after]
    simpa only [subst, instantiate_under] using out
  | cast _ eq ih =>
    exact (M.conversion (substitution_preserves_conversion eq σ) (.refl _)).mp (ih env)

/-- Inline a transparent earlier theorem. Its body and type may themselves
depend on the surrounding context. Both occurrences substitute the same
realizer. -/
theorem transparent_definition {sig : Signature} {run : Observation} (M : Model sig run)
    (sound : ∀ f n k m, sig.replay f n k = some m → run f n m)
    (definition : HasType sig Γ value A) (use : HasType sig (A::Γ) e B)
    (env : Fits M.toProducts Γ σ) :
    M.member (subst σ (subst (single value) B)) (subst σ (subst (single value) e)) := by
  simp only [instantiate_after]
  exact fundamental M sound use (fits_extend env (fundamental M sound definition env))

theorem checked_return {sig : Signature} {run : Observation} (M : Model sig run)
    (sound : ∀ f n k m, sig.replay f n k = some m → run f n m)
    (accepted : (check sig budget [] input (returnsTy (.core f) (.word n) (.word m))).isSome) :
    run f n m := by
  obtain ⟨t, typed⟩ := certificate_sound accepted
  exact M.returns.mp (fundamental M sound typed (fits_empty M.toProducts Term.var))

open Risp.Replay in
def machineReturns (module : Scalar.Module) : Observation := fun f n m =>
  Steps (Scalar.rule module) (Scalar.rule module (Scalar.publicRequest f n),[])
      (.done (.word m,[]),[])

theorem scalar_checked_return (module : Risp.Replay.Scalar.Module)
    (M : Model sig (machineReturns module)) (usesModule : sig.replay = wordReplay module)
    (accepted : (check sig budget [] input (returnsTy (.core f) (.word n) (.word m))).isSome) :
    machineReturns module f n m := by
  apply checked_return M _ accepted
  intro f n k m hit
  rw [usesModule] at hit
  exact wordReplay_sound hit

#print axioms substitution_preserves_conversion
#print axioms fundamental
#print axioms transparent_definition
#print axioms scalar_checked_return

end Risp.LF.Semantics
