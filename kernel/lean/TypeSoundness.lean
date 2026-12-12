import SoundDepth
import SoundPaths

/-!
From source checking to value type safety and resource safety.

The two projections have separate operational meanings. In particular this
file does not assume successful execution, or a simulation between the
ordinary machine's physical storage and the abstract graph.
-/
namespace Risp.Core.Sound

open Risp.CallMachine (Label Value)
open Risp.Machine.Primitives (Values)

/-- Every well-typed call either reaches its nesting limit or produces a
result of the instantiated return type. In particular it cannot fault. -/
theorem call_soundness {m : Module} (valid : m.valid = true)
    {key : Label} {sig : Sig} (declared : key.signature m.program.globals = some sig)
    (args : Values m.program.globals vs (sig.params.map Formal.ty)) (depth : Nat) :
    run m depth key vs = .timeout ∨
      ∃ v, run m depth key vs = .ok v ∧ CallMachine.Typed m.program.globals v sig.result := by
  have safe := run_safe valid depth key sig vs declared args
  cases h : run m depth key vs with
  | ok v => rw [h] at safe; exact .inr ⟨v,rfl,safe⟩
  | timeout => exact .inl rfl
  | fault => rw [h] at safe; contradiction

/-- A single module has both properties, uniformly over its definitions
and all typed calls, including calls made with function values. -/
structure SoundModule (m : Module) : Prop where
  resources : ∀ f ∈ m.defs, Graph.SoundPaths.FunctionSafe m.program f
  calls : ∀ (key : Label) (sig : Sig) (vs : List Value),
    key.signature m.program.globals = some sig →
    Values m.program.globals vs (sig.params.map Formal.ty) →
    ∀ depth, run m depth key vs = .timeout ∨
      ∃ v, run m depth key vs = .ok v ∧ CallMachine.Typed m.program.globals v sig.result

theorem type_soundness (checked : Graph.CheckedModule) : SoundModule checked.source.image :=
  ⟨Graph.SoundPaths.checked_function_safe checked,
    fun _ _ _ declared args => call_soundness checked.source.valid declared args⟩

/-- Unbounded reading of the depth-indexed semantics. A call that ever
returns has a stable, correctly typed answer at all larger depths. -/
theorem limit_soundness {m : Module} (sound : SoundModule m) {key : Label} {sig : Sig}
    (declared : key.signature m.program.globals = some sig)
    (args : Values m.program.globals vs (sig.params.map Formal.ty)) :
    (∀ depth, run m depth key vs = .timeout) ∨
    ∃ v, CallMachine.Typed m.program.globals v sig.result ∧
      ∃ n, ∀ k, n ≤ k → run m k key vs = .ok v := by
  by_cases all : ∀ depth, run m depth key vs = .timeout
  · exact .inl all
  · obtain ⟨n,finished⟩ := Classical.not_forall.mp all
    obtain ⟨v,done,typed⟩ := (sound.calls key sig vs declared args n).resolve_left finished
    exact .inr ⟨v,typed,n,fun _ more => run_stable m more done⟩

/-- Use the same numbering of input datum nodes as the host decoder. -/
def inputs (token : Nat) : List Host.Input → List Value
  | [] => []
  | x::xs => Host.materialize token x :: inputs (token+x.size) xs

theorem inputs_typed (g : Globals) (ok : Host.decodeArgs root token ps xs = some decodedArgs) :
    Values g (inputs token xs) (ps.map Formal.ty) := by
  induction xs generalizing root token ps decodedArgs with
  | nil =>
    cases ps with
    | nil => exact .nil
    | cons => simp [Host.decodeArgs] at ok
  | cons x xs ih =>
    cases ps with
    | nil => simp [Host.decodeArgs] at ok
    | cons f ps =>
      by_cases valid : x.valid = true ∧ f.ty = x.type
      · cases tail : Host.decodeArgs (root+1) (token+x.size) ps xs with
        | none => simp [Host.decodeArgs,guard,valid,tail] at ok
        | some rest =>
          simp only [inputs,List.map_cons,valid.2]
          exact .cons (Host.input_typed x token valid.1) (ih tail)
      · simp [Host.decodeArgs,guard,valid,failure] at ok

/-- Interface errors are distinct from evaluation faults. Use the actual
ordinary machine's public entry check for this source and these inputs. -/
def execute (bytes : ByteArray) (key : Label) (xs : List Host.Input) (depth : Nat) :
    Except String (Result Value) := do
  let checked ← Graph.prepare bytes
  let m := checked.source.image
  let _ ← Machine.initial m key xs
  return run m depth key (inputs 0 xs)

/-- A validated public request also has a well-formed concrete initial state.
For the value semantics, every returned value is portable, valid and has
the promised result type. The time limit counts calls, not VM transitions. -/
theorem source_soundness {bytes : ByteArray} {checked : Graph.CheckedModule} {key : Label}
    (accepted : Graph.prepare bytes = .ok checked)
    (entry : Machine.initial checked.source.image key xs = .ok start) :
    Machine.Prefix.WellFormed start ∧ SoundModule checked.source.image ∧
    ∃ sig, key.signature checked.source.image.program.globals = some sig ∧
      ∀ depth, execute bytes key xs depth = .ok .timeout ∨
        ∃ v x, execute bytes key xs depth = .ok (.ok v) ∧
          CallMachine.Typed checked.source.image.program.globals v sig.result ∧
          Host.encode v = some x ∧ x.type = sig.result ∧ x.valid = true := by
  have sound := type_soundness checked
  refine ⟨Machine.Prefix.initial_wellFormed entry,sound,?_⟩
  have evaluate (depth : Nat) : execute bytes key xs depth =
      .ok (run checked.source.image depth key (inputs 0 xs)) := by
    simp [execute,accepted,entry,Bind.bind,Except.bind,pure,Except.pure]
  simp only [Machine.initial] at entry
  split at entry
  · rename_i sig decodedArgs decoded
    obtain ⟨declared,portable,args⟩ := Host.request_parts decoded
    refine ⟨sig,declared,fun depth => ?_⟩
    rw [evaluate]
    rcases sound.calls key sig _ declared (inputs_typed _ args) depth with limit | ⟨v,ret,typed⟩
    · exact .inl (congrArg Except.ok limit)
    · obtain ⟨x,enc,ty,ok⟩ := Host.encode_portable typed portable
      exact .inr ⟨v,x,congrArg Except.ok ret,typed,enc,ty,ok⟩
  · contradiction

#print axioms type_soundness
#print axioms limit_soundness
#print axioms source_soundness
end Risp.Core.Sound
