import LFDeclarations
import RestrictedIO

/-! Reflection for the source-level WritesText judgment. Public identities and
evidence are distinct LF constants. The evidence recognizer takes its input
from the declaration lookup used to execute and compile the checked module. -/
namespace Risp.WriteContract
open IOCompiler IOCompiler.Observation IOEffects HostEffects
open LF (Term)

def identityKey (f : String) := "#writer/" ++ f
def proofKey (f : String) := "#write-file/" ++ f

def claim (f : String) : Term :=
  .app (.family "WritesText") (.rule (identityKey f))

/-- The I/O front end only accepts monomorphic immutable, owned formals.
Both the module interface and the source visibility list constrain identities. -/
def eligible (m : IOFront.Module) (f : String) : Bool :=
  match m.find? (·.name == f) with
  | none => false
  | some d => d.isPublic && (d.params == [.str,.str]) && (d.result == .unit)

/-- Checked input binders in this front end start at slots zero and one. -/
def writerBody (site : Nat) : IOCompiler.Decl :=
  ⟨[0,1], .host .writeFile ⟨site,false⟩
    (.cons (.place 0 []) (.cons (.place 1 []) .nil))⟩

def bodySite : (d : IOCompiler.Decl) → Option {site : Nat // d = writerBody site}
  | ⟨[0,1], .host .writeFile ⟨site,false⟩ (.cons (.place 0 []) (.cons (.place 1 []) .nil))⟩ =>
      some ⟨site,rfl⟩
  | _ => none

def derive (m : IOFront.Module) (f : String) :
    Option {site : Nat // IOArtifact.program m f = some (writerBody site)} := do
  guard (eligible m f)
  let d ← (IOArtifact.program m f).attach
  let checked ← bodySite d.val
  return ⟨checked.val, d.property.trans (congrArg some checked.property)⟩

/-- Perform the exact same classification for the two hidden LF names in each
declaration. The introduction rule can only be issued after successful reflection. -/
def ruleType (m : IOFront.Module) (names : List String) (internal : String) : Option Term :=
  match names.find? (fun f => proofKey f == internal) with
  | some f => (derive m f).map (fun _ => claim f)
  | none => do
    let f ← names.find? (fun f => identityKey f == internal)
    if eligible m f then some (.family "FileWriter") else none

def written (site : Nat) (path text : String) : Tree Val :=
  .ask (.writeFile path text) (fun _ => .done .unit) (some site)

def WritesText (m : IOFront.Module) (f : String) (site : Nat) : Prop :=
  ∀ depth path text,
    IOCEK.invoke (IOArtifact.program m) (depth+1) f [.str path,.str text] = written site path text ∧
    native (compileProgram (IOArtifact.program m)) (depth+1) f [.str path,.str text] = written site path text

/-- Equality of interaction trees quantifies over every admissible host reply,
including errors. No host operation occurs in the evidence checker. -/
theorem derive_sound (checked : IOArtifact.program m f = some (writerBody site)) :
    WritesText m f site := by
  intro depth path text
  rw [IOCEK.invoke_eq_source, native_eq_source, source, checked]
  exact ⟨rfl,rfl⟩

theorem ruleType_sound {m names internal f} (accepted : ruleType m names internal = some (claim f)) :
    f ∈ names ∧ ∃ site, WritesText m f site := by
  unfold ruleType at accepted
  cases h : names.find? (fun n => proofKey n == internal) with
  | some n =>
    cases hd : derive m n with
    | none => simp [h,hd] at accepted
    | some checked =>
      have same : identityKey n = identityKey f := by simpa [h,hd,claim] using accepted
      have eq : n = f := by simpa [identityKey] using same
      subst f
      exact ⟨List.mem_of_find?_eq_some h,checked.val, derive_sound checked.property⟩
  | none =>
    cases hi : names.find? (fun n => identityKey n == internal) with
    | none => simp [h,hi] at accepted
    | some n => cases ha : eligible m n <;> simp [h,hi,ha,claim] at accepted

/-- A composed proof may reuse earlier LF theorems. As with Returns, soundness is
relative to a model of the earlier declarations and the meaning of the indexed
judgment. The concrete reflection rule above discharges its own executable premise. -/
theorem checked_claim (m : IOFront.Module) (wordRun : LF.Semantics.Observation)
    (model : LF.Semantics.Model sig wordRun)
    (meaning : ∀ f t, model.member (claim f) t ↔ ∃ site, WritesText m f site)
    (replay : ∀ f n k y, sig.replay f n k = some y → wordRun f n y)
    (accepted : (LF.check sig fuel [] proof (claim f)).isSome) :
    ∃ site, WritesText m f site := by
  obtain ⟨t, typed⟩ := LF.certificate_sound accepted
  apply (meaning f t).mp
  simpa only [LF.Semantics.subst_id] using
    (LF.Semantics.fundamental model replay typed (LF.Semantics.fits_empty model.toProducts LF.Term.var))

/-- When this direct writer is denied, the failed request occurs at its source
site and all files retain their exact pre-call contents, with any pending fault. -/
theorem restricted_denied {m f site} (checked : WritesText m f site) (g : RestrictedIO.Grants)
    (depth : Nat) (path text : String) (w : World) (denied : g.write path = false) :
    let i := observe (RestrictedIO.handler g) (IOCEK.invoke (IOArtifact.program m) (depth+1)
      f [.str path,.str text]) w
    let c := observe (RestrictedIO.handler g) (native (compileProgram (IOArtifact.program m))
      (depth+1) f [.str path,.str text]) w
    c = i ∧ i.state.files = w.files ∧
      i.result = some (.error (locatedError (.writeFile path text) (some site) "permission denied")) := by
  dsimp only
  obtain ⟨hi,hc⟩ := checked depth path text
  rw [hi,hc]
  simp [written,observe, RestrictedIO.handler, RestrictedIO.dispatch,denied]

/-- A successful permission and fault-free write atomically publishes exactly
the encoded source argument and preserves every distinct directory entry. -/
theorem restricted_allowed {m f site} (checked : WritesText m f site) (g : RestrictedIO.Grants)
    (depth : Nat) (path text : String) (w : World) (allowed : g.write path = true)
    (noFault : w.schedule = []) :
    let i := observe (RestrictedIO.handler g) (IOCEK.invoke (IOArtifact.program m) (depth+1)
      f [.str path,.str text]) w
    let c := observe (RestrictedIO.handler g) (native (compileProgram (IOArtifact.program m))
      (depth+1) f [.str path,.str text]) w
    c = i ∧ i.result = some (.ok .unit) ∧ i.state.files = store w.files path (bytes text) := by
  dsimp only
  obtain ⟨hi,hc⟩ := checked depth path text
  rw [hi,hc]
  simp [written,observe, RestrictedIO.handler, RestrictedIO.dispatch,allowed,noFault,deviceWrite]

#print axioms ruleType_sound
#print axioms restricted_denied
#print axioms restricted_allowed

def exampleSource := include_str "write-text.risp"

private def sourceClaim : Option Term :=
  (IOFront.prepare exampleSource.toUTF8).toOption.bind
    (fun m => ruleType m ["save"] (proofKey "save"))

set_option maxRecDepth 10000 in
set_option cbv.maxSteps 1000000 in
private theorem checked_source : sourceClaim = some (claim "save") := by
  unfold sourceClaim IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

/-- Check the shipped file all the way from its original bytes. Editing the
function to swap its arguments breaks the computational certificate above. -/
theorem shipped_writer : ∃ m, IOFront.prepare exampleSource.toUTF8 = .ok m ∧
    ∃ site, WritesText m "save" site := by
  have checked := checked_source
  unfold sourceClaim at checked
  cases h : IOFront.prepare exampleSource.toUTF8 with
  | error _ => rw [h] at checked; contradiction
  | ok m =>
    rw [h] at checked
    exact ⟨m,rfl,(ruleType_sound (names := ["save"]) (internal := proofKey "save") checked).2⟩

#print axioms shipped_writer
end Risp.WriteContract
