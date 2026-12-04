import IORefinement
import FactoryIO

/-!
File grants for the restricted text host. Each path is the name of one exact
directory entry. The caller fixes the grants for the whole computation. The
model has independent entries and assumes no external filesystem changes.
-/
namespace Risp.RestrictedIO
open IOEffects HostEffects IOCompiler IOCompiler.Observation

structure Grants where
  read : String → Bool
  write : String → Bool
  stderr : Bool

def permits (g : Grants) : Request → Bool
  | .readFile path => g.read path
  | .writeFile path _ => g.write path
  | .eprint _ => g.stderr
  | .attempt q => permits g q
  | _ => false

/-- The checked form delivers an ordinary failure value to its continuation. -/
def rejection : (q : Request) → Except String (Reply q)
  | .attempt q => .ok (rejection q)
  | _ => .error "permission denied"

/-- Concrete text effects on granted entries. A failed write does not publish a
replacement. File identity here is the granted name; the runtime implements the
entry model with an owned parent directory and atomic replacement. -/
def dispatch (g : Grants) (fault : Option Fault) (d : Devices) :
    (q : Request) → Except String (Reply q) × Devices
  | .attempt q =>
      let (reply, next) := dispatch g fault d q
      (.ok reply, next)
  | .readFile path =>
      if g.read path then
        match fault with
        | none => ((d.files path).elim (.error "file not found") decode, d)
        | some _ => (.error "read failure", d)
      else (.error "permission denied", d)
  | .writeFile path text =>
      if g.write path then
        match fault with
        | none => (.ok (), deviceWrite d path (bytes text))
        | some _ => (.error "write failure", d)
      else (.error "permission denied", d)
  | .eprint text =>
      if g.stderr then respond (.eprint text) d fault else (.error "permission denied", d)
  | _ => (.error "permission denied", d)

/-- A denial changes no device, even if the program catches it or there was a pending fault. -/
theorem denied_unchanged (g : Grants) (q : Request) (fault : Option Fault) (d : Devices)
    (denied : permits g q = false) : dispatch g fault d q = (rejection q, d) := by
  induction q with
  | attempt q ih => simp only [dispatch, rejection, ih denied]
  | _ => simp_all [permits, dispatch, rejection]

/-- During a successful or failed authorized write, other directory entries keep their bytes. -/
theorem dispatch_frame (g : Grants) (p : String) (ungranted : g.write p = false)
    (q : Request) (fault : Option Fault) (d : Devices) :
    (dispatch g fault d q).2.files p = d.files p := by
  induction q with
  | attempt q ih => exact ih
  | readFile path => cases fault <;> by_cases h : g.read path <;> simp [dispatch, h]
  | writeFile path text =>
    by_cases h : g.write path
    · have ne : p ≠ path := by intro eq; subst path; simp [ungranted] at h
      cases fault <;> simp [dispatch, h, deviceWrite, store, ne]
    · simp [dispatch, h]
  | eprint text =>
    by_cases h : g.stderr
    · simp only [dispatch,h, if_true]
      cases fault with
      | none => rfl
      | some f => cases f <;> rfl
    · simp [dispatch,h]
  | _ => rfl

def handler (g : Grants) : Handler World := fun q w =>
  let tick := w.schedule.head?.getD {}
  let (reply, next) := dispatch g tick.fault w.toDevices q
  (reply, { w with toDevices := next, requests := w.requests ++ [q], schedule := w.schedule.drop 1 })

/-- Every continuation, including a callback selected or returned by the program, runs
under the caller's original grants. The result covers failure, divergence prefixes and
ordinary returns; previously authorized writes to other entries can persist. -/
theorem observe_frame (g : Grants) (p : String) (ungranted : g.write p = false)
    (tree : Tree α) (w : World) :
    (observe (handler g) tree w).state.files p = w.files p := by
  induction tree generalizing w with
  | done | cutoff | failed => rfl
  | ask q k site ih =>
    have frame : ((handler g) q w).2.files p = w.files p := dispatch_frame g p ungranted q _ _
    cases step : (handler g) q w with
    | mk reply next =>
      simp only [step] at frame
      cases reply with
      | error why => simpa [observe, step] using frame
      | ok r => simpa [observe, step] using (ih r next).trans frame

/-- Both semantics have the same report and preserve every ungranted file.
This applies to the higher-order I/O model at every finite invocation depth. -/
theorem both_engines (g : Grants) (program : Program) (depth : Nat) (name : String)
    (args : List Val) (w : World) (path : String) (ungranted : g.write path = false) :
    let interpreted := observe (handler g) (IOCEK.invoke program depth name args) w
    let compiled := observe (handler g) (native (compileProgram program) depth name args) w
    compiled = interpreted ∧ interpreted.state.files path = w.files path := by
  exact ⟨by simp only [native_eq_source, IOCEK.invoke_eq_source], observe_frame g path ungranted _ _⟩

/-- For the actual checked writer in examples/factory-io.risp, make a closure, pass it
the payload and observe the whole computation. On a fault-free host with stderr and
the captured destination granted, the program publishes the payload and preserves
the bytes (or absence) of any ungranted sibling. -/
theorem checked_writer (g : Grants) (dest sibling text : String) (depth : Nat) (w : World)
    (canLog : g.stderr = true) (canWrite : g.write dest = true)
    (keep : g.write sibling = false) (noFault : w.schedule = []) :
    let session := fun (invoke : String → List Val → Tree Val) =>
      (invoke "writer" [.str dest]).bind (fun f => applyFn invoke f [.str text])
    let interpreted := observe (handler g) (session (IOCEK.invoke FactoryIO.program (depth+1))) w
    let compiled := observe (handler g) (session (native (compileProgram FactoryIO.program) (depth+1))) w
    compiled = interpreted ∧ interpreted.result = some (.ok .unit) ∧
      interpreted.state.files dest = some (bytes text) ∧
      interpreted.state.files sibling = w.files sibling := by
  dsimp only
  obtain ⟨createI, createC⟩ := FactoryIO.creation dest depth
  obtain ⟨writeI, writeC⟩ := FactoryIO.invocation dest text depth
  have traceI := congrArg (fun tree => tree.bind (fun f =>
      applyFn (IOCEK.invoke FactoryIO.program (depth+1)) f [.str text])) createI
  have traceC := congrArg (fun tree => tree.bind (fun f =>
      applyFn (native (compileProgram FactoryIO.program) (depth+1)) f [.str text])) createC
  simp only [Tree.bind_ask, Tree.bind_done, writeI, writeC] at traceI traceC
  rw [traceI, traceC]
  refine ⟨rfl, ?_, ?_, observe_frame g sibling keep _ _⟩
  all_goals simp [observe, handler, dispatch, noFault, canLog, canWrite, respond, service, deviceWrite, store]

/-- Reusable grants are fixed by the caller. This extra state is the set of
exact names whose single write attempt is still available. -/
structure OnceWorld where
  world : World
  remaining : String → Bool

def writeTarget : Request → Option String
  | .writeFile path _ => some path
  | .attempt q => writeTarget q
  | _ => none

def available (g : Grants) (w : OnceWorld) : Grants :=
  { g with write := fun p => g.write p || w.remaining p }

def onceHandler (g : Grants) : Handler OnceWorld := fun q w =>
  let (answer, next) := handler (available g w) q w.world
  (answer, ⟨next, fun p => w.remaining p && decide (writeTarget q ≠ some p)⟩)

/-- Selecting the entry uses its grant for this attempt, even on a filesystem
error and even when the call has a checked result. Parsing the flags, looking
at a plan and reading its input do not use the write attempt. -/
theorem attempt_spends (g : Grants) (q : Request) (p : String) (w : OnceWorld)
    (selected : writeTarget q = some p) : ((onceHandler g) q w).2.remaining p = false := by
  simp [onceHandler, selected]

/-- After the first attempt, a continuation can neither change that entry nor
regain its write grant. This is also the frame property for a name that never
had any grant. A denial or failure does not roll back an earlier allowed write. -/
theorem spent_frame (g : Grants) (p : String) (noRepeat : g.write p = false)
    (tree : Tree α) (w : OnceWorld) (spent : w.remaining p = false) :
    let final := (observe (onceHandler g) tree w).state
    final.world.files p = w.world.files p ∧ final.remaining p = false := by
  induction tree generalizing w with
  | done | cutoff | failed => exact ⟨rfl, spent⟩
  | ask q k site ih =>
    have unavailable : (available g w).write p = false := by simp [available, noRepeat, spent]
    have frame : ((onceHandler g) q w).2.world.files p = w.world.files p :=
      dispatch_frame (available g w) p unavailable q _ _
    have stillSpent : ((onceHandler g) q w).2.remaining p = false := by simp [onceHandler, spent]
    cases step : (onceHandler g) q w with
    | mk reply next =>
      simp only [step] at frame stillSpent
      cases reply with
      | error why => simpa [observe, step] using And.intro frame stillSpent
      | ok r =>
        obtain ⟨tail, finalSpent⟩ := ih r next stillSpent
        simpa [observe, step] using And.intro (tail.trans frame) finalSpent

/-- A second call, even through an arbitrary callback or retry loop, cannot
modify the one-shot entry after the first write request. -/
theorem after_one_attempt (g : Grants) (p : String) (noRepeat : g.write p = false)
    (q : Request) (selected : writeTarget q = some p) (w : OnceWorld) (continuation : Tree α) :
    let next := ((onceHandler g) q w).2
    (observe (onceHandler g) continuation next).state.world.files p = next.world.files p :=
  (spent_frame g p noRepeat continuation _ (attempt_spends g q p w selected)).1

theorem once_both_engines (g : Grants) (program : Program) (depth : Nat)
    (name : String) (args : List Val) (w : OnceWorld) :
    observe (onceHandler g) (native (compileProgram program) depth name args) w =
    observe (onceHandler g) (IOCEK.invoke program depth name args) w := by
  simp only [native_eq_source, IOCEK.invoke_eq_source]

end Risp.RestrictedIO
