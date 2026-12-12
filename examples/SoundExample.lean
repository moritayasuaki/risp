import SoundScalar
import Examples

/-! Instantiate the general proof with the exact distributed source. -/
namespace Risp.Examples
open Risp.Core
open Risp.Core.Sound
open Risp.Compiler (Body)
open Risp.Compiler.Invocation (Arg)

private def inc : Definition := incrementImage.defs[0]

/-- The reconstructed expression reads the actual parameter at byte 14. -/
private def incBody : Body inc where
  kind := .word
  tree := .add32 (.variable .word 14) (.word 1)
  source := rfl
  result := rfl
  distinct := by decide
  bound := rfl

/-- All word inputs, including wraparound. The ordinary evaluator uses a
transition budget and the value semantics needs one level of call depth. -/
theorem increment_agreement (n : UInt32) (extra : Nat) :
    execute incrementSource.toUTF8 ⟨"inc",[]⟩ [.word n] (extra+1) = .ok (.ok (.word (n+1))) ∧
    observe incrementSource ⟨"inc",[]⟩ [.word n] 64 = .ok (.word (n+1)) := by
  let arg : Arg := ⟨14,.word,false,n,rfl⟩
  have agree := scalar_agreement increment_checked incBody [arg] rfl rfl rfl
  exact ⟨agree.1 extra,increment_returns n⟩

#print axioms increment_agreement
end Risp.Examples
