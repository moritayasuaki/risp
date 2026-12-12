import RestrictedIO

/-!
The desktop editor's console capability, distinct from the script runner's file
grants. Host requests are attempts, including requests a guest may catch with
`try-`. Only a request reaching `respond` can perform a host effect. The
pre-opened streams and fault schedule are inputs to this model.
-/
namespace Risp.EditorConsole
open IOEffects HostEffects IOCompiler IOCompiler.Observation

/-- The Rust console forwards six methods. HostIo.next_line uses read_line. -/
def console : List Effect :=
  [.print, .eprint, .readLine, .nextLine, .readStdinBytes, .writeStdoutBytes, .writeStderrBytes]

def permits (q : Request) : Bool := decide (q.effect ∈ console)

@[simp] theorem permits_iff (q : Request) : permits q = true ↔ q.effect ∈ console := by
  simp [permits]

@[simp] theorem attempt_permits (q : Request) : permits (.attempt q) = permits q := rfl

/-- A denied request cannot reach a host service, even a partially failing one.
Denial messages are normalized to the same permission error as RestrictedIO. -/
def dispatch (fault : Option Fault) (d : Devices) (q : Request) :
    Except String (Reply q) × Devices :=
  if permits q then respond q d fault else (RestrictedIO.rejection q, d)

theorem denied_unchanged (fault : Option Fault) (d : Devices) (q : Request)
    (denied : permits q = false) : dispatch fault d q = (RestrictedIO.rejection q, d) := by
  simp [dispatch, denied]

theorem allowed_as_console (fault : Option Fault) (d : Devices) (q : Request)
    (allowed : permits q = true) : dispatch fault d q = respond q d fault := by
  simp [dispatch, allowed]

theorem attempt_dispatch (fault : Option Fault) (d : Devices) (q : Request) :
    dispatch fault d (.attempt q) = (.ok (dispatch fault d q).1, (dispatch fault d q).2) := by
  cases h : permits q <;> simp [dispatch, h, RestrictedIO.rejection, attempt_preserves_effect]

/-- Retain everything except stream contents and input chunk boundaries.
In particular the complete disk, clock, signals and process services remain. -/
def protectedState (d : Devices) : Devices :=
  { d with stdinChunks := [], stdin := [], stdout := [], stderr := [] }

private theorem respond_protected (fault : Option Fault) (d : Devices) (q : Request)
    (allowed : q.effect ∈ console) :
    protectedState (respond q d fault).2 = protectedState d := by
  induction q with
  | attempt r ih => exact ih allowed
  | _ =>
    simp [console, Request.effect] at allowed
    all_goals cases fault with
      | none => first | rfl | simp only [respond, service]; split <;> rfl
      | some f => cases f <;> rfl

theorem dispatch_protected (fault : Option Fault) (d : Devices) (q : Request) :
    protectedState (dispatch fault d q).2 = protectedState d := by
  unfold dispatch
  split
  · exact respond_protected fault d q ((permits_iff q).mp ‹_›)
  · rfl

theorem dispatch_frame (fault : Option Fault) (d : Devices) (q : Request) (p : String) :
    (dispatch fault d q).2.files p = d.files p :=
  congrArg (fun s => s.files p) (dispatch_protected fault d q)

/-- The observation transcript records every attempt, including denials. The
world's service log records only requests forwarded to the host. Signals are
unavailable to this host. Each request advances the external fault schedule. -/
def handler : Handler World := fun q w =>
  let tick := w.schedule.head?.getD {}
  let (answer, next) := dispatch tick.fault w.toDevices q
  let forwarded := if permits q then w.requests ++ [q] else w.requests
  (answer, {w with toDevices := next, requests := forwarded, schedule := w.schedule.drop 1})

def forwarded (q : Request) : List Request := if permits q then [q] else []

def services (events : List Event) : List Request :=
  events.flatMap fun e => forwarded e.request

theorem services_console (events : List Event) (q : Request) (member : q ∈ services events) :
    q.effect ∈ console := by
  obtain ⟨e, _, h⟩ := List.mem_flatMap.mp member
  unfold forwarded at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact (permits_iff _).mp ‹_›
  · contradiction

structure Safe (w : World) (r : Report α World) : Prop where
  protectedDevices : protectedState r.state.toDevices = protectedState w.toDevices
  exactLog : r.state.requests = w.requests ++ services r.events
  denied : ∀ e ∈ r.events, permits e.request = false → e.reply = RestrictedIO.rejection e.request

/-- Every finite observation of an arbitrary adaptive guest. In particular this
covers cutoff, a failed console write and recovery after a denied operation. -/
theorem observe_safe (tree : Tree α) (w : World) : Safe w (observe handler tree w) := by
  induction tree generalizing w with
  | done | cutoff | failed =>
    constructor
    · rfl
    · exact (List.append_nil _).symm
    · simp [observe]
  | ask q k site ih =>
    have frame : protectedState (handler q w).2.toDevices = protectedState w.toDevices :=
      dispatch_protected _ _ _
    have log : (handler q w).2.requests = w.requests ++ forwarded q := by
      cases hp : permits q <;> simp [handler, forwarded, hp]
    have reject : permits q = false → (handler q w).1 = RestrictedIO.rejection q := by
      intro h
      exact congrArg Prod.fst (denied_unchanged _ _ q h)
    cases step : handler q w with
    | mk answer next =>
      simp only [step] at frame log reject
      cases answer with
      | error msg =>
        simp only [observe, step]
        constructor
        · exact frame
        · simpa [services] using log
        · simpa using reject
      | ok reply =>
        have tail := ih reply next
        simp only [observe, step]
        constructor
        · exact tail.protectedDevices.trans frame
        · simp [tail.exactLog, log, services]
        · simp only [List.forall_mem_cons]
          exact ⟨reject, tail.denied⟩

theorem observe_frame (tree : Tree α) (w : World) (p : String) :
    (observe handler tree w).state.files p = w.files p :=
  congrArg (fun s => s.files p) (observe_safe tree w).protectedDevices

/-- All newly performed effects belong to the console set. The log may have
contained unrelated requests before this guest started. -/
theorem observe_authorized (tree : Tree α) (w : World) :
    ∃ added, (observe handler tree w).state.requests = w.requests ++ added ∧
      ∀ q ∈ added, q.effect ∈ console :=
  ⟨_, (observe_safe tree w).exactLog, services_console _⟩

theorem both_engines (program : Program) (depth : Nat) (name : String)
    (args : List Val) (w : World) :
    let interpreted := observe handler (IOCEK.invoke program depth name args) w
    let compiled := observe handler (native (compileProgram program) depth name args) w
    compiled = interpreted ∧ Safe w interpreted ∧ Safe w compiled :=
  ⟨by simp only [native_eq_source, IOCEK.invoke_eq_source], observe_safe _ _, observe_safe _ _⟩

def streams (d : Devices) := (d.stdinChunks, d.stdin, d.stdout, d.stderr)

/-- The guest sees the streams and the schedule of console faults. Signal
arrivals, filesystem contents, environment and process answers may differ. -/
def SameConsole (a b : World) : Prop :=
  streams a.toDevices = streams b.toDevices ∧ a.schedule.map Tick.fault = b.schedule.map Tick.fault

private theorem respond_depends_on_streams (fault : Option Fault) (a b : Devices)
    (same : streams a = streams b) (q : Request) (allowed : q.effect ∈ console) :
    (respond q a fault).1 = (respond q b fault).1 ∧
    streams (respond q a fault).2 = streams (respond q b fault).2 := by
  cases a
  cases b
  simp [streams] at same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  induction q with
  | attempt r ih =>
    obtain ⟨reply, next⟩ := ih allowed
    exact ⟨congrArg Except.ok reply, next⟩
  | _ =>
    simp [console, Request.effect] at allowed
    all_goals cases fault with
      | none => first | exact ⟨rfl, rfl⟩ | simp only [respond, service]; split <;> exact ⟨rfl, rfl⟩
      | some f => cases f <;> exact ⟨rfl, rfl⟩

theorem dispatch_depends_on_streams (fault : Option Fault) (a b : Devices)
    (same : streams a = streams b) (q : Request) :
    (dispatch fault a q).1 = (dispatch fault b q).1 ∧
    streams (dispatch fault a q).2 = streams (dispatch fault b q).2 := by
  unfold dispatch
  split
  · exact respond_depends_on_streams fault a b same q ((permits_iff q).mp ‹_›)
  · exact ⟨rfl, same⟩

private theorem fault_schedule {a b : List Tick} (same : a.map Tick.fault = b.map Tick.fault) :
    (a.head?.getD {}).fault = (b.head?.getD {}).fault ∧
      (a.drop 1).map Tick.fault = (b.drop 1).map Tick.fault := by
  cases a <;> cases b <;> simp_all

theorem matching : IORefinement.Matching SameConsole handler handler := by
  intro q a b same
  obtain ⟨fault, rest⟩ := fault_schedule same.2
  simp only [handler, SameConsole, fault]
  obtain ⟨reply, next⟩ := dispatch_depends_on_streams (b.schedule.head?.getD {}).fault
    a.toDevices b.toDevices same.1 q
  exact ⟨reply, next, rest⟩

/-- Changing any protected device or signal sequence cannot change the
returned value, failure, requests, argument payloads, replies or final
streams for the same guest and console inputs. -/
theorem noninterference (tree : Tree α) {a b : World} (same : SameConsole a b) :
    IORefinement.SameReport SameConsole (observe handler tree a) (observe handler tree b) :=
  IORefinement.observe_matching matching tree a b same

/-- The checked writer from examples/factory-io.risp can log creation. Calling
its closure attempts a write, which fails before the service sees the path or
payload. The source machine and compiled semantics agree on the whole report. -/
theorem checked_writer (path text : String) (depth : Nat) (w : World) (quiet : w.schedule = []) :
    let session := fun (call : Dispatch) =>
      (call "writer" [.str path]).bind fun f => applyFn call f [.str text]
    let source := observe handler (session (IOCEK.invoke FactoryIO.program (depth + 1))) w
    let target := observe handler (session (native (compileProgram FactoryIO.program) (depth + 1))) w
    target = source ∧
    source.events.map Event.request = [.eprint "opening", .writeFile path text] ∧
    source.state.requests = w.requests ++ [.eprint "opening"] ∧
    source.state.stderr = w.stderr ++ lineBytes "opening" ∧
    source.state.files = w.files ∧
    source.result = some (.error (locatedError (.writeFile path text) (some 236) "permission denied")) := by
  obtain ⟨createI, createC⟩ := FactoryIO.creation path depth
  obtain ⟨applyI, applyC⟩ := FactoryIO.invocation path text depth
  dsimp only
  simp only [createI, createC, Tree.bind_ask, Tree.bind_done, applyI, applyC]
  cases w
  simp only at quiet
  subst_vars
  exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩

end Risp.EditorConsole
