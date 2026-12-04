import CompilerInvocation
import CompilerLibrary
import LibraryPreparation

namespace Risp.Compiler.Artifact
open Risp.Core
open Risp.Host (Input)
open Risp.CallMachine (Label)

def withSource {α : Type} (source : ByteArray) (operation : Module → Except String α) : Except String α :=
  match Graph.prepare source with
  | .error _ => .error "could not prepare ordinary source or residual"
  | .ok checked => operation checked.source.image

theorem withSource_ok {α : Type} {result : α} (operation : Module → Except String α) :
    withSource source operation = .ok result ↔
      ∃ checked, Graph.prepare source = .ok checked ∧ operation checked.source.image = .ok result := by
  cases prep : Graph.prepare source <;> simp [withSource,prep]

/-- The validated Rust result can be replayed from the original ordinary
    source bytes for every sufficiently large source execution budget. -/
theorem predicted_observation
    (ok : withSource source (fun m => Invocation.predict m rust name inputs) = .ok result) :
    ∃ checked, Graph.prepare source = .ok checked ∧ ∃ cost, ∀ fuel ≥ cost,
      nativeObservation checked.source.image ⟨name,[]⟩ inputs fuel = .ok result := by
  obtain ⟨checked,prep,answer⟩ := (withSource_ok _).mp ok
  exact ⟨checked,prep,Invocation.predict_sound answer⟩

def checkOutput (m : Module) (stdout : String) (call : Label) (inputs : List Input)
    (budget : Nat) : Except String Unit := do
  let expected ← nativeObservation m call inputs budget
  unless expected = stdout do throw "compiled output differs from the specified call"

theorem accepted_observation :
    withSource source (fun m => checkOutput m stdout call inputs budget) = .ok () ↔
      ∃ checked, Graph.prepare source = .ok checked ∧
        nativeObservation checked.source.image call inputs budget = .ok stdout := by
  rw [withSource_ok]
  have same (m : Module) : checkOutput m stdout call inputs budget = .ok () ↔
      nativeObservation m call inputs budget = .ok stdout := by
    cases run : nativeObservation m call inputs budget with
    | error e => simp [checkOutput,run,bind,Except.bind]
    | ok value =>
      by_cases eq : value = stdout <;> simp [checkOutput,run,eq,bind,Except.bind,pure,Except.pure,throw]
  simp only [same]

/-- The standard-library fast path checks the original bytes before it uses
    the cached source theorem, covering the same CFG tests as ordinary files. -/
theorem accepted_library (src : source = Risp.Core.Library.source.toUTF8)
    (pass : Library.accepts Risp.Core.Library.source rust = true) :
    (Graph.prepare source).map (fun c => c.source.image) = .ok Risp.Core.Library.image ∧
    rust = Library.rustText := ⟨src ▸ Risp.Core.Library.library_prepared,(Library.checked_library pass).2.1⟩

#print axioms predicted_observation
#print axioms accepted_observation
#print axioms accepted_library
end Risp.Compiler.Artifact
