import ContArtifact
import ContSubstitution

/-! The source checker verifies a generic body under its declared bounds.
Type application substitutes in the calling interface. The interpreter
dispatches to the same body at every instance, and the Rust item uses the
same lowering with explicit type arguments. -/
namespace Risp.ContPoly
open ContLinear IOCompiler
open IOFront (Ty)

structure Scheme where
  generics : List (String × Bool)
  params : List Ty
  result : Ty
  code : ContLinear.Decl true

/-- Select the checked source signature together with the code in the CPS
dispatch table. An ordinary function does not supply an owned entry. -/
def load (defs : IOFront.Module) (m : ContLinear.Module) (name : String) : Option Scheme := do
  let d ← defs.find? (·.name == name)
  let code ← m.cps name
  return ⟨d.generics, d.params, d.result, code⟩

theorem loaded_code {defs m name s} (found : load defs m name = some s) :
    m.cps name = some s.code := by
  unfold load at found
  cases h : defs.find? (·.name == name) with
  | none => simp [h] at found
  | some d =>
    cases hc : m.cps name with
    | none => simp [h,hc] at found
    | some c => simp [h,hc] at found; cases found; rfl

def Scheme.instantiate (s : Scheme) (actuals : List Ty) :
    Except String ((List Ty × Ty) × ContLinear.Decl true) := do
  let sig ← IOFront.instantiateTypes s.generics s.params s.result actuals
  return (sig, s.code)

/-- The same substitution is applied to the continuation input, its answer,
the function's result, and every ordinary argument. Its code is shared. -/
theorem specialize (s : Scheme) (actuals ps : List Ty) (a r : Ty)
    (formals : s.params = ps ++ [.contTy a r]) (result : s.result = r)
    (allowed : IOFront.validActuals s.generics actuals = true) :
    s.instantiate actuals = .ok
      ((ps.map (Ty.subst actuals) ++ [.contTy (a.subst actuals) (r.subst actuals)],
        r.subst actuals), s.code) := by
  simp [Scheme.instantiate, IOFront.instantiateTypes, allowed, formals, result,
    Ty.subst, bind, Except.bind, pure, Except.pure]

def interpretedCPS (m : ContLinear.Module) (depth : Nat) :=
  source m (IOCEK.invoke m.basis depth) depth true

def compiledCPS (m : ContLinear.Module) (depth : Nat) :=
  nativeRun (lowerModule m) (IOCompiler.native (compileProgram m.basis) depth) depth true

theorem same_call (m : ContLinear.Module) (depth : Nat) :
    compiledCPS m depth = interpretedCPS m depth := by
  simp [compiledCPS, interpretedCPS, compiler_correct, IOCEK.invoke_eq_source, native_eq_source]

/-- For a CPS call made with an existing live identity, each prefix resumes
that identity at most once, and every normally returning call resumes it once. -/
theorem entry_reports (m : ContLinear.Module) (name : String) (vs : List Val)
    (depth token next : Nat) (live : token < next) (host : IOEffects.Handler σ)
    (world : σ) (control : ControlObserver σ := passive) :
    let r := observe host (compiledCPS m depth name vs) token next world control
    r = observe host (interpretedCPS m depth name vs) token next world control ∧
      Forwarded token r := by
  rw [same_call]
  exact ⟨rfl, owned_usage host _ token next live world control⟩

/-- Byte validation identifies the complete Rust artifact and supplies the
checked generic signatures and the erased CPS entries. Every accepted type
application preserves the owned calling convention and its observations. -/
theorem checked_instances {kind bytes rust m} (checked : ContArtifact.check kind bytes rust = .ok m) :
    ∃ defs, ContFront.elaborate bytes = .ok (defs,m) ∧
      ContArtifact.render kind defs (lowerModule m) (bytes.size + 2) = .ok rust ∧
      ∀ (name : String) (s : Scheme), load defs m name = some s →
      ∀ (actuals ps : List Ty) (a r : Ty), s.params = ps ++ [.contTy a r] → s.result = r →
      IOFront.validActuals s.generics actuals = true →
      m.cps name = some s.code ∧
      lowerModule m true name = some ⟨s.code.params, lower s.code.body⟩ ∧
      s.instantiate actuals = .ok
        ((ps.map (Ty.subst actuals) ++ [.contTy (a.subst actuals) (r.subst actuals)], r.subst actuals), s.code) ∧
      ∀ (vs : List Val) (depth token next : Nat), token < next →
      ∀ (host : IOEffects.Handler σ) (world : σ) (control : ControlObserver σ),
      let report := observe host (compiledCPS m depth name vs) token next world control
      report = observe host (interpretedCPS m depth name vs) token next world control ∧
        Forwarded token report := by
  obtain ⟨⟨defs, sourceOK, rustOK⟩, _⟩ := ContArtifact.checked checked
  refine ⟨defs, sourceOK, rustOK, ?_⟩
  intro name s found actuals ps a r formals result allowed
  have selected := loaded_code found
  refine ⟨selected, ?_, specialize s actuals ps a r formals result allowed, fun vs depth token next live host world control =>
    entry_reports m name vs depth token next live host world control⟩
  simp [lowerModule, ContLinear.lookup, selected]

#print axioms checked_instances
end Risp.ContPoly
