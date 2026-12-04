import LFDeclarations
import CompilerCalls

/-! Reflection for WordAffine. A successful check carries a proof of termination
and the result of the ordinary public call for every possible word input. -/
namespace Risp.LF.Affine
open Risp.Compiler Risp.Compiler.Invocation
open Risp.Machine.Canonical (executesWord)

abbrev Coefficients := UInt32 × UInt32

def applyWord (p : Coefficients) (x : UInt32) := p.1 * x + p.2

/-- Slot zero is the argument after renaming resolved identifiers to argument slots. -/
def reflect (e : Rust .word) : Option {p : Coefficients //
    ∀ v : Valuation, e.eval v = applyWord p (v .word 0)} :=
  match e with
  | .word c => some ⟨(0,c), by intro; simp [Rust.eval,applyWord]⟩
  | .variable .word 0 => some ⟨(1,0), by intro; simp [Rust.eval,applyWord]⟩
  | .add32 l r => do
    let ⟨(a,b),hl⟩ ← reflect l
    let ⟨(c,d),hr⟩ ← reflect r
    return ⟨(a+c,b+d), by
      intro v
      rw [Rust.eval, hl, hr]
      simp only [applyWord, UInt32.add_mul]
      ac_rfl⟩
  | _ => none

private def wordArg (binder : Nat) (isMut : Bool) (x : UInt32) : Arg :=
  ⟨binder,.word,isMut,x,rfl⟩

def Evidence (m : Risp.Core.Module) (name : String) :=
  {p : Coefficients // ∀ n, executesWord m name n (applyWord p n)}

/-- Reconstruct the arithmetic tree from the checked definition. Body.source
ties it to the exact ordinary IR. The public caller proof includes frame cleanup. -/
def derive (m : Risp.Core.Module) (name : String) : Option (Evidence m name) := do
  let hit ← (m.defs.find? (·.label == name)).attach
  let d := hit.val
  if label : d.label = name then
    if publicName : Risp.LastUse.Front.identifier d.label = true then
      let some ⟨.word,e,source,result,distinct,bound⟩ := body? d | none
      let b : Body d := ⟨.word,e,source,result,distinct,bound⟩
      let [p] := d.sig.params | none
      let mutParam := p.mode == .mutOwner
      if shape : d.sig = ⟨[],[(wordArg p.id mutParam 0).formal],.word⟩ then
        let ⟨coeff,correct⟩ ← reflect (e.rename (argNames d))
        return ⟨coeff, by
          intro n
          let xs := [wordArg p.id mutParam n]
          have named : m.defs.find? (·.label == d.label) = some d := label ▸ hit.property
          have sig : d.sig = ⟨[],xs.map Arg.formal,b.kind.ty⟩ := shape
          obtain ⟨start,_,cost,init,_,_,_,run⟩ := scalar_driver b xs named publicName sig
          refine ⟨start,cost,?_,?_⟩
          · simpa [xs, Arg.actual, wordArg, input, ←label] using init
          · have v := correct (valuation xs)
            have ans := run cost (Nat.le_refl _)
            change Risp.Machine.run m cost start = .ok (.word ((e.rename (argNames d)).eval (valuation xs))) at ans
            rw [v] at ans
            exact ans⟩
      else none
    else none
  else none

def claim (f : String) (p : Coefficients) : Term :=
  .app (.app (.app (.family "WordAffine") (.core f)) (.word p.1)) (.word p.2)

/-- Internal proof constants are inaccessible to source identifiers. Their LF
types are computed exclusively from public executable definitions. -/
def key (name : String) := "#affine/" ++ name

def ruleType (m : Risp.Core.Module) (publicNames : List String) (internal : String) : Option Term := do
  let f ← publicNames.find? fun n => key n == internal
  let checked ← derive m f
  return claim f checked.val

theorem ruleType_sound (ok : ruleType m names internal = some ty) :
    ∃ f ∈ names, ∃ p, ty = claim f p ∧ ∀ n, executesWord m f n (applyWord p n) := by
  unfold ruleType at ok
  cases h : names.find? (fun n => key n == internal) with
  | none => simp [h] at ok
  | some f =>
    cases c : derive m f with
    | none => simp [h,c] at ok
    | some evidence =>
      exact ⟨f,List.mem_of_find?_eq_some h,evidence.val,
        (by simpa [h,c] using ok.symm),evidence.property⟩

/-- A user can reuse the proof in arbitrary well-typed LF terms. As for Returns,
the LF semantic theorem is relative to a model for the earlier declarations.
ruleType_sound supplies the executable truth of the built-in reflection rule. -/
theorem checked_claim (m : Risp.Core.Module) (M : Semantics.Model sig (executesWord m))
    (meaning : ∀ f p t, M.member (claim f p) t ↔ ∀ n, executesWord m f n (applyWord p n))
    (replayOK : ∀ f x k y, sig.replay f x k = some y → executesWord m f x y)
    (accepted : (check sig fuel [] proof (claim f p)).isSome) :
    ∀ n, executesWord m f n (applyWord p n) := by
  obtain ⟨t, typed⟩ := certificate_sound accepted
  apply (meaning f p t).mp
  simpa only [Semantics.subst_id] using
    (Semantics.fundamental M replayOK typed (Semantics.fits_empty M.toProducts Term.var))

#print axioms ruleType_sound
#print axioms checked_claim
end Risp.LF.Affine
