import LFSoundness
import CoreReplay

namespace Risp.LF.FullCore
open Risp.Machine.Canonical (replayWord executesWord)

/-- Interpret this exact ordinary module's LF return family by its portable
    host driver and finite executions of the full evaluator, including cleanup. -/
def signatureReplay (m : Risp.Core.Module) (physical : Nat) (f : String) (input : UInt32) (k : Nat) : Option UInt32 :=
  (replayWord m f input k physical).toOption

theorem checked_return (m : Risp.Core.Module) (physical : Nat)
    (model : Semantics.Model sig (executesWord m)) (usesModule : sig.replay = signatureReplay m physical)
    (accepted : (check sig fuel [] proof (returnsTy (.core f) (.word n) (.word w))).isSome) :
    executesWord m f n w := by
  apply Semantics.checked_return model _ accepted
  intro name x k y hit
  rw [usesModule] at hit
  cases eq : replayWord m name x k physical with
  | error msg => simp [signatureReplay,eq,Except.toOption] at hit
  | ok z =>
    simp [signatureReplay,eq,Except.toOption] at hit
    exact hit ▸ Risp.Machine.Canonical.replay_word_runs eq

#print axioms checked_return
end Risp.LF.FullCore
