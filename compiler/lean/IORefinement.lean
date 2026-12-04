import IOArtifact
import IOObservations
import HostEffects
import IOPolySound
import IOFactorySound

/-! Relate independent host implementations and connect complete checked artifacts
to byte streams, file contents, replies, and the remaining signal schedule. -/
namespace Risp.IORefinement
open IOCompiler IOCompiler.Observation IOEffects

/-- Hosts may have different internal types. Related initial states must return the
same reply (including an error) and stay related after each matching request. -/
def Matching (rel : σ → τ → Prop) (left : Handler σ) (right : Handler τ) : Prop :=
  ∀ q a b, rel a b → (left q a).1 = (right q b).1 ∧ rel (left q a).2 (right q b).2

structure SameReport (rel : σ → τ → Prop) (a : Report α σ) (b : Report α τ) : Prop where
  events : a.events = b.events
  outcome : a.result = b.result
  hosts : rel a.state b.state

theorem observe_matching {rel : σ → τ → Prop} {left : Handler σ} {right : Handler τ}
    (sync : Matching rel left right) (t : Tree α) (a : σ) (b : τ) (initial : rel a b) :
    SameReport rel (observe left t a) (observe right t b) := by
  induction t generalizing a b with
  | done | cutoff | failed => exact ⟨rfl, rfl, initial⟩
  | ask q k site ih =>
    obtain ⟨reply,next⟩ := sync q a b initial
    cases ha : left q a with
    | mk x a' =>
      cases hb : right q b with
      | mk y b' =>
        simp only [ha,hb] at reply next
        subst y
        cases x with
        | error e =>
          simp only [observe, ha, hb]
          exact ⟨rfl, rfl, next⟩
        | ok x =>
          have sub := ih x a' b' next
          simp only [observe, ha, hb]
          exact ⟨congrArg (_ :: ·) sub.events, sub.outcome, sub.hosts⟩

/-- Translate once, then run on two synchronised hosts. This also permits a fault to
commit different internal representations of the same partial stream/file write. -/
theorem compiled_matching (p : Program) (depth : Nat) (name : String) (args : List Val)
    {rel : σ → τ → Prop} {left : Handler σ} {right : Handler τ}
    (sync : Matching rel left right) {a : σ} {b : τ} (initial : rel a b) :
    SameReport rel (observe left (IOCEK.invoke p depth name args) a)
      (observe right (native (compileProgram p) depth name args) b) := by
  rw [native_eq_source, IOCEK.invoke_eq_source]
  exact observe_matching sync _ _ _ initial

open HostEffects (World handle)

/-- For any checked standalone invocation and virtual initial world, the complete
observations agree (including interleaving, errors and a possibly partial final write).
The final world contains the contents of *every* path and the remaining input. -/
theorem checked_observation {bytes rust m name args}
    (ok : IOArtifact.check bytes rust (.call name args) = .ok m) (d : Nat) (w : World) :
    IOFront.prepare bytes = .ok m ∧
    IOArtifact.renderArtifact m (compileProgram (IOArtifact.program m)) (.call name args) = .ok rust ∧
    observe handle (native (compileProgram (IOArtifact.program m)) d name args) w =
      observe handle (IOCEK.invoke (IOArtifact.program m) d name args) w := by
  exact ⟨(IOArtifact.checked ok).1, (IOArtifact.checked ok).2, by rw [native_eq_source, IOCEK.invoke_eq_source]⟩

/-- Without fixing recursion depth, the CEK and the target have exactly the same
finite observation prefixes and exactly the same completed reports. -/
theorem invocations_equivalent (p : Program) (name : String) (args : List Val)
    (h : Handler σ) (s : σ) :
    (∀ es, HasPrefix (fun n => IOCEK.invoke p n name args) h s es ↔
           HasPrefix (fun n => native (compileProgram p) n name args) h s es) ∧
    (∀ r, Completes (fun n => IOCEK.invoke p n name args) h s r ↔
          Completes (fun n => native (compileProgram p) n name args) h s r) := by
  simp only [native_eq_source, IOCEK.invoke_eq_source, iff_self, implies_true, and_self]

private theorem portable_targets (v : Val) (h : (IOFront.Ty.ofVal v).isSome = true) :
    IORows.valueTargets v = [] := by
  induction v with
  | word | unit | strings | bytes | words | commands | signed | envMap | boolean | str => rfl
  | fnVal | closed => contradiction
  | pair a b l r =>
    cases ha : IOFront.Ty.ofVal a <;> cases hb : IOFront.Ty.ofVal b <;>
      simp_all [IOFront.Ty.ofVal, IORows.valueTargets]

/-- Portable public calls contain no pointers, even inside pairs. All later function
values in an accepted invocation originate from addresses taken in the module. -/
theorem admissible_call {bytes rust m name args}
    (ok : IOArtifact.check bytes rust (.call name args) = .ok m) :
    IORows.ValidArgs (IORows.addressTaken m.decls) args := by
  intro v hv
  simp [IORows.ValidVal, portable_targets v (IOArtifact.checked_args_portable ok v hv)]

/-- A variable names a formal and an invocation of that formal. The first
    invocation is written (row i); subsequent ones use (row i k), k ≥ 1. -/
def readStageScheme (arity cap : Nat) (text : String) : Except String IOFactoryRows.Scheme := do
  let [.group children _] ← IOReader.readString text | throw "expected an effect list"
  let row : IOFactoryRows.Scheme ← children.mapM fun
    | .atom n _ => do
      let some op := IORows.allEffects.find? (·.name == n) | throw s!"unknown effect {n}"
      return .op op
    | .group (.atom "row" _ :: .atom index _ :: stage) _ => do
      let some i := index.toNat? | throw "expected a decimal row parameter index"
      unless i < arity do throw "row parameter outside function signature"
      match stage with
      | [] => return .param i 0
      | [.atom k _] =>
        let some k := k.toNat? | throw "expected a decimal callback stage"
        unless 0 < k && k < cap do throw "returned callback stage outside the module's row parameters"
        return .param i k
      | _ => throw "expected (row I) or (row I K)"
    | _ => throw "expected an effect name, (row I), or (row I K)"
  unless row.Nodup do throw "duplicate row entry"
  return row

def readScheme (arity : Nat) (text : String) : Except String IOPolyRows.Scheme := do
  return (← readStageScheme arity 1 text).map fun
    | .op op => .op op
    | .param i _ => .param i

def formatStageScheme (row : IOFactoryRows.Scheme) : String :=
  let tokens := row.map fun
    | .op op => op.name
    | .param i 0 => s!"(row {i})"
    | .param i k => s!"(row {i} {k})"
  "(" ++ " ".intercalate tokens ++ ")"

def formatScheme (row : IOPolyRows.Scheme) : String :=
  formatStageScheme (row.map fun | .op op => .op op | .param i => .param i 0)

def stageCovers (inferred claim : IOFactoryRows.Scheme) : Bool :=
  inferred.all claim.contains || IORows.allEffects.all (fun op => claim.contains (.op op))

theorem stageCovers_sound {inferred claim} (ok : stageCovers inferred claim = true)
    (ρ : Nat → Nat → IORows.Row) : IOFactoryRows.denote ρ inferred ⊆ IOFactoryRows.denote ρ claim := by
  obtain subset | full := Bool.or_eq_true_iff.mp ok
  · exact IOFactoryRows.denote_mono ρ (fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp subset _ h))
  · intro op _
    have listed : op ∈ IORows.allEffects := by cases op <;> simp [IORows.allEffects]
    exact List.mem_flatMap.mpr ⟨.op op, List.contains_iff_mem.mp (List.all_eq_true.mp full _ listed),
      List.mem_singleton_self op⟩

/-- The concrete parser is also used by clients of the closed-row proof. -/
def readRow (text : String) : Except String IORows.Row := do
  return (← readScheme 0 text).filterMap fun | .op op => some op | .param _ => none

def coversScheme (m : IOFront.Module) (name : String) (row : IOPolyRows.Scheme) : Bool :=
  (IOPolyRows.infer m.decls name).run.all row.contains ||
    IORows.allEffects.all (fun op => row.contains (.op op))

/-- Substitution preserves a checked upper bound for every choice of callback rows. -/
theorem coversScheme_sound {m name row} (checked : coversScheme m name row = true)
    (ρ : Nat → IORows.Row) :
    IOPolyRows.denote ρ (IOPolyRows.infer m.decls name).run ⊆ IOPolyRows.denote ρ row := by
  obtain subset | full := Bool.or_eq_true_iff.mp checked
  · exact IOPolyRows.denote_mono ρ (fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp subset _ h))
  · intro op _
    have listed : op ∈ IORows.allEffects := by cases op <;> simp [IORows.allEffects]
    exact List.mem_flatMap.mpr ⟨.op op, List.contains_iff_mem.mp (List.all_eq_true.mp full _ listed),
      List.mem_singleton_self op⟩

def covers (m : IOFront.Module) (name : String) (row : IORows.Row) : Bool :=
  (IORows.infer m.decls name).all row.contains

/-- One accepted artifact establishes equality of the entire report and bounds the
events in that report by a checked row, for arbitrary host replies and call depths.
No provenance hypothesis is required of the caller of the artifact checker. -/
theorem checked_row_observation {bytes rust m name args}
    (ok : IOArtifact.check bytes rust (.call name args) = .ok m)
    (row : IORows.Row) (bound : covers m name row = true)
    (depth : Nat) (h : Handler σ) (s : σ) :
    let p := IOArtifact.program m
    let interpreted := observe h (IOCEK.invoke p depth name args) s
    let compiled := observe h (native (compileProgram p) depth name args) s
    compiled = interpreted ∧ ∀ e ∈ interpreted.events, e.request.effect ∈ row := by
  constructor
  · simp only [native_eq_source, IOCEK.invoke_eq_source]
  · intro e event
    have included := IORows.observed_cek m.decls depth name args (admissible_call ok) h s e event
    exact List.contains_iff_mem.mp (List.all_eq_true.mp bound _ included)

/-- A finite prefix can also come from an invocation that never returns. It is
accepted by both engines, and each observed operation belongs to the checked row. -/
theorem checked_row_prefix {bytes rust m name args}
    (ok : IOArtifact.check bytes rust (.call name args) = .ok m)
    (row : IORows.Row) (bound : covers m name row = true)
    (h : Handler σ) (s : σ) (events : List Event) :
    let p := IOArtifact.program m
    let target := fun n => native (compileProgram p) n name args
    let machine := fun n => IOCEK.invoke p n name args
    (HasPrefix target h s events ↔ HasPrefix machine h s events) ∧
    (HasPrefix target h s events → ∀ e ∈ events, e.request.effect ∈ row) := by
  dsimp only
  have same := (invocations_equivalent (IOArtifact.program m) name args h s).1 events
  refine ⟨same.symm, fun observed => ?_⟩
  obtain ⟨n, suffix, he⟩ := same.mpr observed
  intro e mem
  apply (checked_row_observation ok row bound n h s).2 e
  rw [← he]
  exact List.mem_append_left _ mem

/-- An internal Risp caller can supply function values to a function in a
    validated translation. Every substitution bounding those values bounds
    the same ordered report from the interpreter and compiled target. -/
theorem checked_function_scheme {bytes rust artifact m}
    (ok : IOArtifact.check bytes rust artifact = .ok m)
    (name : String) (args : List Val) (ρ : Nat → IORows.Row)
    (admissible : IOPolyRows.ArgsOK m.decls ρ args)
    (row : IOPolyRows.Scheme) (bound : coversScheme m name row = true)
    (depth : Nat) (h : Handler σ) (s : σ) :
    IOArtifact.renderArtifact m (compileProgram (IOArtifact.program m)) artifact = .ok rust ∧
    let p := IOArtifact.program m
    let interpreted := observe h (IOCEK.invoke p depth name args) s
    let compiled := observe h (native (compileProgram p) depth name args) s
    compiled = interpreted ∧ ∀ e ∈ interpreted.events, e.request.effect ∈ IOPolyRows.denote ρ row := by
  refine ⟨(IOArtifact.checked ok).2, by simp only [native_eq_source, IOCEK.invoke_eq_source], ?_⟩
  intro e he
  exact coversScheme_sound bound _ (IOPolyRows.observed_cek m.decls depth name args ρ admissible h s e he)

/-- A public invocation supplies portable arguments, whose callback rows may
    all be taken as empty. -/
theorem checked_scheme_observation {bytes rust m name args}
    (ok : IOArtifact.check bytes rust (.call name args) = .ok m)
    (row : IOPolyRows.Scheme) (bound : coversScheme m name row = true)
    (depth : Nat) (h : Handler σ) (s : σ) :
    let p := IOArtifact.program m
    let interpreted := observe h (IOCEK.invoke p depth name args) s
    let compiled := observe h (native (compileProgram p) depth name args) s
    compiled = interpreted ∧
      ∀ e ∈ interpreted.events, e.request.effect ∈ IOPolyRows.denote (fun _ => []) row := by
  have admissible : IOPolyRows.ArgsOK m.decls (fun _ => []) args :=
    IOPolyRows.ArgsOK.portable fun v mem =>
      portable_targets v (IOArtifact.checked_args_portable ok v mem)
  exact (checked_function_scheme ok name args _ admissible row bound depth h s).2

/-- Script arguments are fresh portable values on each invocation. From the
same accepted executable, every successful decoding admits the empty callback
substitution and the inferred main row bounds both ordered event reports. -/
theorem checked_script_scheme {bytes rust m argv args}
    (ok : IOArtifact.check bytes rust .script = .ok m)
    (parsed : IOArtifact.scriptArguments m argv = .ok args)
    (row : IOPolyRows.Scheme) (bound : coversScheme m "main" row = true)
    (depth : Nat) (h : Handler σ) (s : σ) :
    let p := IOArtifact.program m
    let interpreted := observe h (IOCEK.invoke p depth "main" args) s
    let compiled := observe h (native (compileProgram p) depth "main" args) s
    compiled = interpreted ∧
      ∀ e ∈ interpreted.events, e.request.effect ∈ IOPolyRows.denote (fun _ => []) row := by
  have admissible : IOPolyRows.ArgsOK m.decls (fun _ => []) args :=
    IOPolyRows.ArgsOK.portable fun v mem => portable_targets v (IOArtifact.script_args_portable parsed v mem)
  exact (checked_function_scheme ok "main" args _ admissible row bound depth h s).2

/-- The checker can certify one row in a chain while retaining the inferred
contract for the others. The returned value in StageReport can be invoked
repeatedly, starting each time from the preceding report's host state. -/
theorem checked_factory_stage {bytes rust artifact m}
    (certificate : IOArtifact.check bytes rust artifact = .ok m)
    (name : String) (args : List Val) (ρ : Nat → IOFactoryRows.StageRows)
    (admissible : IOFactoryRows.ArgsOK m.decls ρ args)
    (stage : Nat) (claim : IOFactoryRows.Scheme)
    (checked : stageCovers (IOFactoryRows.infer m.callbackDepth m.decls name stage) claim = true)
    (depth : Nat) (h : Handler σ) (s : σ) :
    IOArtifact.renderArtifact m (compileProgram (IOArtifact.program m)) artifact = .ok rust ∧
    IOFactoryRows.StageReport m.decls (fun k => IOFactoryRows.denote ρ
      (if k = stage then claim else IOFactoryRows.infer m.callbackDepth m.decls name k))
      depth name args h s := by
  refine ⟨(IOArtifact.checked certificate).2,
    (IOFactoryRows.observed m.callbackDepth m.decls depth name args ρ admissible h s).weaken ?_⟩
  intro k
  by_cases eq : k = stage
  · subst k
    simpa using stageCovers_sound checked ρ
  · simp only [if_neg eq, List.Subset.refl]

/-- Portable command-line arguments supply no callback at any stage. -/
theorem portable_factory_args {bytes rust m name args}
    (ok : IOArtifact.check bytes rust (.call name args) = .ok m) :
    IOFactoryRows.ArgsOK m.decls (fun _ _ => []) args :=
  IOFactoryRows.ArgsOK.portable fun v mem =>
    portable_targets v (IOArtifact.checked_args_portable ok v mem)

/-- For a validated artifact, the factory and the closure it actually returns
obey their own inferred rows. The invocation keeps the saved environment and
starts in the host state left by creation. -/
theorem checked_closure_invocation {bytes rust artifact m}
    (certificate : IOArtifact.check bytes rust artifact = .ok m)
    (name : String) (args : List Val) (ρ : Nat → IOFactoryRows.StageRows)
    (admissible : IOFactoryRows.ArgsOK m.decls ρ args)
    (depth : Nat) (h : Handler σ) (s : σ) :
    let rows := fun k => IOFactoryRows.denote ρ (IOFactoryRows.infer m.callbackDepth m.decls name k)
    let made := observe h (IOCEK.invoke (IOArtifact.program m) depth name args) s
    IOArtifact.renderArtifact m (compileProgram (IOArtifact.program m)) artifact = .ok rust ∧
    IOFactoryRows.StageReport m.decls rows depth name args h s ∧
    ∀ v, made.result = some (.ok v) → ∀ closure ∈ IOFactoryRows.callbacks v,
      ∀ nextDepth actuals, IORows.ValidArgs (IORows.addressTaken m.decls) actuals →
        IOFactoryRows.CallbackReport m.decls (fun k => rows (k+1)) nextDepth closure actuals h made.state := by
  have first := IOFactoryRows.observed m.callbackDepth m.decls depth name args ρ admissible h s
  exact ⟨(IOArtifact.checked certificate).2, first, first.returned_call⟩

end Risp.IORefinement
