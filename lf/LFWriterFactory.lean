import LFWriteContract

/-! LF reflection for a factory that logs a literal and closes over its path.
The captured argument and the argument of the later call occupy different
slots in the lifted function. Both declaration lookups are checked. -/
namespace Risp.WriterFactoryContract
open IOCompiler IOCompiler.Observation IOEffects HostEffects
open LF (Term)

def identityKey (f : String) := "#writer-factory/" ++ f
def proofKey (f : String) := "#by-writer-factory/" ++ f
def claim (f : String) : Term :=
  .app (.family "LogsThenWritesCaptured") (.rule (identityKey f))

private def callback := IOFront.Ty.fnTy [.str] .unit

def eligible (m : IOFront.Module) (f : String) : Bool :=
  match m.find? (·.name == f) with
  | some d => d.isPublic && d.params == [.str] && d.result == callback
  | none => false

structure Creation where
  logSite : Nat
  message : String
  target : String
  rustType : String

def Creation.body (c : Creation) : Decl :=
  ⟨[0], .block (.dropThen (.host .eprint ⟨c.logSite,false⟩ (.cons (.lit (.str c.message)) .nil))
          (.close c.target c.rustType (.cons (.place 0 []) .nil)))⟩

def creationOf : (d : Decl) → Option {c : Creation // d = c.body}
  | ⟨[0], .block (.dropThen (.host .eprint ⟨site,false⟩ (.cons (.lit (.str msg)) .nil))
           (.close target ty (.cons (.place 0 []) .nil)))⟩ =>
      some ⟨⟨site,msg,target,ty⟩,rfl⟩
  | _ => none

structure Witness (m : IOFront.Module) (f : String) where
  creation : Creation
  writeSite : Nat
  factoryFound : IOArtifact.program m f = some creation.body
  callbackFound : IOArtifact.program m creation.target = some (WriteContract.writerBody writeSite)

def derive (m : IOFront.Module) (f : String) : Option (Witness m f) := do
  guard (eligible m f)
  let factory ← (IOArtifact.program m f).attach
  let c ← creationOf factory.val
  let lifted ← m.find? (·.name == c.val.target)
  guard (!lifted.isPublic && lifted.captureCount == 1 && lifted.params == [.str,.str] &&
    lifted.result == .unit && c.val.rustType == callback.rust .closureHost)
  let body ← (IOArtifact.program m c.val.target).attach
  let site ← WriteContract.bodySite body.val
  return ⟨c.val,site.val, factory.property.trans (congrArg some c.property),
    body.property.trans (congrArg some site.property)⟩

def ruleType (m : IOFront.Module) (names : List String) (internal : String) : Option Term :=
  match names.find? (fun f => proofKey f == internal) with
  | some f => (derive m f).map fun _ => claim f
  | none => do
    let f ← names.find? (fun f => identityKey f == internal)
    if eligible m f then some (.family "WriterFactory") else none

def Creation.saved (c : Creation) (path : String) := packClosure c.target [.str path]
def Creation.logged (c : Creation) (path : String) : Tree Val :=
  .ask (.eprint c.message) (fun _ => .done (c.saved path)) (some c.logSite)

/-- Successful creation yields the very callback whose saved value the second
stage invokes. Each stage has a single request, including its location and its
continuation on every host reply. Depth and payload can be chosen afresh. -/
structure Behavior (m : IOFront.Module) (f : String) (c : Creation) (writeSite : Nat) : Prop where
  create : ∀ depth path,
    IOCEK.invoke (IOArtifact.program m) (depth+1) f [.str path] = c.logged path ∧
    native (compileProgram (IOArtifact.program m)) (depth+1) f [.str path] = c.logged path
  invoke : ∀ depth path text,
    applyFn (IOCEK.invoke (IOArtifact.program m) (depth+1)) (c.saved path) [.str text] =
        WriteContract.written writeSite path text ∧
    applyFn (native (compileProgram (IOArtifact.program m)) (depth+1)) (c.saved path) [.str text] =
        WriteContract.written writeSite path text

def LogsThenWritesCaptured (m : IOFront.Module) (f : String) : Prop :=
  ∃ c site, Behavior m f c site

theorem witness_sound (w : Witness m f) : Behavior m f w.creation w.writeSite := by
  constructor
  · intro depth path
    rw [IOCEK.invoke_eq_source, native_eq_source, source, w.factoryFound]
    exact ⟨rfl,rfl⟩
  · intro depth path text
    simpa only [Creation.saved, packClosure, List.foldl_cons, List.foldl_nil, applyFn] using
      WriteContract.derive_sound w.callbackFound depth path text

theorem ruleType_sound {m names internal f} (accepted : ruleType m names internal = some (claim f)) :
    f ∈ names ∧ LogsThenWritesCaptured m f := by
  unfold ruleType at accepted
  cases h : names.find? (fun n => proofKey n == internal) with
  | some n =>
    cases hd : derive m n with
    | none => simp [h,hd] at accepted
    | some w =>
      have same : identityKey n = identityKey f := by simpa [h,hd,claim] using accepted
      have eq : n = f := by simpa [identityKey] using same
      subst f
      exact ⟨List.mem_of_find?_eq_some h,w.creation,w.writeSite,witness_sound w⟩
  | none =>
    cases hi : names.find? (fun n => identityKey n == internal) with
    | none => simp [h,hi] at accepted
    | some n => cases ha : eligible m n <;> simp [h,hi,ha,claim] at accepted

theorem checked_claim (m : IOFront.Module) (wordRun : LF.Semantics.Observation)
    (model : LF.Semantics.Model sig wordRun)
    (meaning : ∀ f t, model.member (claim f) t ↔ LogsThenWritesCaptured m f)
    (replay : ∀ f n k y, sig.replay f n k = some y → wordRun f n y)
    (accepted : (LF.check sig fuel [] proof (claim f)).isSome) : LogsThenWritesCaptured m f := by
  obtain ⟨t, typed⟩ := LF.certificate_sound accepted
  apply (meaning f t).mp
  simpa only [LF.Semantics.subst_id] using
    (LF.Semantics.fundamental model replay typed (LF.Semantics.fits_empty model.toProducts LF.Term.var))

def session (invoke : Dispatch) (f path text : String) : Tree Val :=
  (invoke f [.str path]).bind fun cb => applyFn invoke cb [.str text]

def requests (c : Creation) (site : Nat) (path text : String) : Tree Val :=
  .ask (.eprint c.message) (fun _ => WriteContract.written site path text) (some c.logSite)

/-- On a host error during creation the write continuation is never reached.
A successful log is followed by the actual closure's call, in the resulting
host state. These equalities also cover partial writes on hosts allowing them. -/
theorem session_exact (b : Behavior m f c site) (depth : Nat) (path text : String) :
    session (IOCEK.invoke (IOArtifact.program m) (depth+1)) f path text = requests c site path text ∧
    session (native (compileProgram (IOArtifact.program m)) (depth+1)) f path text =
      requests c site path text := by
  obtain ⟨hi,hc⟩ := b.create depth path
  obtain ⟨wi,wc⟩ := b.invoke depth path text
  simp [session, hi, hc, Creation.logged, Tree.bind_ask, Tree.bind_done, wi, wc, requests]

/-- Denying stderr prevents the closure from being returned or invoked, even
when the path would otherwise be writable. -/
theorem creation_denied (b : Behavior m f c site) (g : RestrictedIO.Grants)
    (depth : Nat) (path text : String) (w : World) (denied : g.stderr = false) :
    let i := observe (RestrictedIO.handler g)
      (session (IOCEK.invoke (IOArtifact.program m) (depth+1)) f path text) w
    let t := observe (RestrictedIO.handler g)
      (session (native (compileProgram (IOArtifact.program m)) (depth+1)) f path text) w
    t = i ∧ i.state.toDevices = w.toDevices ∧
      i.result = some (.error (locatedError (.eprint c.message) (some c.logSite) "permission denied")) := by
  dsimp only
  obtain ⟨hi,ht⟩ := session_exact b depth path text
  rw [hi,ht]
  simp [requests,observe,RestrictedIO.handler,RestrictedIO.dispatch,denied]

/-- A denied later write preserves the successful creation log and all file bytes. -/
theorem write_denied (b : Behavior m f c site) (g : RestrictedIO.Grants)
    (depth : Nat) (path text : String) (w : World) (allowed : g.stderr = true)
    (denied : g.write path = false) (noFault : w.schedule = []) :
    let i := observe (RestrictedIO.handler g)
      (session (IOCEK.invoke (IOArtifact.program m) (depth+1)) f path text) w
    let t := observe (RestrictedIO.handler g)
      (session (native (compileProgram (IOArtifact.program m)) (depth+1)) f path text) w
    t = i ∧ i.state.stderr = w.stderr ++ lineBytes c.message ∧ i.state.files = w.files ∧
      i.result = some (.error (locatedError (.writeFile path text) (some site) "permission denied")) := by
  dsimp only
  obtain ⟨hi,ht⟩ := session_exact b depth path text
  rw [hi,ht]
  simp [requests,WriteContract.written,observe,RestrictedIO.handler,RestrictedIO.dispatch,
    allowed,denied,noFault,respond,service]

/-- With the two grants and fault-free replies, both stages succeed and every
other entry keeps its exact bytes or absence. -/
theorem restricted_allowed (b : Behavior m f c site) (g : RestrictedIO.Grants)
    (depth : Nat) (path text : String) (w : World) (logOK : g.stderr = true)
    (writeOK : g.write path = true) (noFault : w.schedule = []) :
    let i := observe (RestrictedIO.handler g)
      (session (IOCEK.invoke (IOArtifact.program m) (depth+1)) f path text) w
    let t := observe (RestrictedIO.handler g)
      (session (native (compileProgram (IOArtifact.program m)) (depth+1)) f path text) w
    t = i ∧ i.result = some (.ok .unit) ∧ i.state.stdout = w.stdout ∧
      i.state.stderr = w.stderr ++ lineBytes c.message ∧ i.state.files = store w.files path (bytes text) := by
  dsimp only
  obtain ⟨hi,ht⟩ := session_exact b depth path text
  rw [hi,ht]
  simp [requests,WriteContract.written,observe,RestrictedIO.handler,RestrictedIO.dispatch,
    logOK,writeOK,noFault,respond,service,deviceWrite]

private def sourceClaim : Option Term :=
  (IOFront.prepare FactoryIO.sourceText.toUTF8).toOption.bind
    (fun m => ruleType m ["writer"] (proofKey "writer"))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
private theorem checked_source : sourceClaim = some (claim "writer") := by
  unfold sourceClaim FactoryIO.sourceText IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

/-- From the distributed multi-function example, through the LF reflection
rule and both declaration lookups, to the exact two-stage behavior. -/
theorem shipped_factory : ∃ m, IOFront.prepare FactoryIO.sourceText.toUTF8 = .ok m ∧
    LogsThenWritesCaptured m "writer" := by
  have checked := checked_source
  unfold sourceClaim at checked
  cases h : IOFront.prepare FactoryIO.sourceText.toUTF8 with
  | error _ => rw [h] at checked; contradiction
  | ok m =>
    rw [h] at checked
    exact ⟨m,rfl,(ruleType_sound (names := ["writer"]) (internal := proofKey "writer") checked).2⟩

#print axioms ruleType_sound
#print axioms session_exact
#print axioms restricted_allowed
#print axioms shipped_factory
end Risp.WriterFactoryContract
