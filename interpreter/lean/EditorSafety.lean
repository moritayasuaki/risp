import EditorBudget
import EditorConsoleSource
import EditorLaunch
import EditorFilter

/-!
Restricted Run as a monitored worker. One event presents at most one guest
operation with the cost incurred since the preceding operation. Splitting a
computation into smaller events accounts for intermediate peaks. An arbitrary
list of events overapproximates adaptive programs, failed evaluations and
subsequent REPL commands. We make no assumption of termination.

The meter specifies the committed work of an ideal budget enforcer. Physical
CPU accounting, coverage of native allocations between samples, deployment of
the sandbox and faithful translation of host requests are external obligations.
A stopped worker retains the last accepted readings, not postmortem OS usage.
-/
namespace Risp.EditorSafety
open EditorBudget IOEffects HostEffects EditorLaunch

structure Meter where
  cpu : Nat := 0
  live : Nat := 0
  deriving Repr, DecidableEq

def Within (m : Meter) : Prop := m.cpu < cpuLimit ∧ m.live ≤ memory

/-- Allocation is a resize from zero. Freeing is a resize to zero. -/
structure Cost where
  cpu : Nat := 0
  old : Nat := 0
  newSize : Nat := 0
  deriving Repr, DecidableEq

def next (m : Meter) (c : Cost) : Meter :=
  ⟨m.cpu + c.cpu, m.live - c.old + c.newSize⟩

/-- Reject an invalid release and return no credit for it. A busy step can
exhaust the budget even if the program makes no host requests. -/
def debit (m : Meter) (c : Cost) : Except Nat Meter :=
  if c.old > m.live then .error isolationExit
  else if m.cpu + c.cpu ≥ cpuLimit then .error cpuExit
  else if admits m.live (c.newSize - c.old) then .ok (next m c)
  else .error memoryExit

/-- Exact accounting, including the converse. No clipping a cost to fit. -/
theorem debit_iff (m : Meter) (c : Cost) (m' : Meter) (safe : Within m) :
    debit m c = .ok m' ↔
      c.old ≤ m.live ∧ m' = next m c ∧ Within m' := by
  constructor
  · intro accepted
    unfold debit at accepted
    split at accepted
    · contradiction
    next valid =>
      split at accepted
      · contradiction
      next cpu =>
        split at accepted
        next yes =>
          cases accepted
          have held := Nat.le_of_not_gt valid
          exact ⟨held, rfl, Nat.lt_of_not_ge cpu, (resize_iff _ _ _ held safe.2).mp yes⟩
        · contradiction
  · rintro ⟨held, rfl, within⟩
    have yes := (resize_iff _ _ _ held safe.2).mpr within.2
    exact (if_neg (Nat.not_lt_of_ge held) : debit m c = _).trans
      ((if_neg (Nat.not_le_of_lt within.1)).trans (if_pos yes))

/-- Fold only committed steps. The sum of charges is independent of how
many interactions the guest uses, including idle steps. -/
def account : Meter → List Cost → Except Nat Meter
  | m, [] => .ok m
  | m, c :: cs =>
    match debit m c with
    | .ok m' => account m' cs
    | .error code => .error code

theorem conserved (cs : List Cost) (m result : Meter) (ok : Within m)
    (committed : account m cs = .ok result) :
    Within result ∧
    result.cpu = m.cpu + (cs.map Cost.cpu).sum ∧
    result.live + (cs.map Cost.old).sum = m.live + (cs.map Cost.newSize).sum := by
  induction cs generalizing m with
  | nil =>
    simp [account] at committed
    subst result
    exact ⟨ok, by simp⟩
  | cons c cs ih =>
    cases h : debit m c with
    | error code => simp [account, h] at committed
    | ok n =>
      obtain ⟨held, rfl, valid⟩ := (debit_iff _ _ _ ok).mp h
      obtain ⟨bound, cpu, live⟩ := ih _ valid (by simpa [account, h] using committed)
      refine ⟨bound, ?_, ?_⟩
      all_goals simp only [next, List.map_cons, List.sum_cons] at *
      all_goals omega

inductive Operation where
  | request (q : Request)
  | loadModule (name : String)
  | compute
  | reset
  | sample (footprint : Nat)
  | terminate (code : Nat)

structure Event where
  op : Operation
  cost : Cost := {}

/-- Only resolved built-in module identifiers, never filesystem paths. -/
def embedded : List String :=
  ["std/cli", "std/http", "std/sqlite", "std/json", "std/csv",
   "std/date", "std/os", "std/core", "std/test"]

inductive Phase where
  | active (mode : Mode)
  | stopped (code : Nat)
  deriving DecidableEq, Repr

structure Worker where
  phase : Phase
  world : World
  meter : Meter := {}
  modules : List String := []

/-- A successful setup supplies the initial accounting, including the
snapshot and startup. Failure includes unsupported platforms. -/
def boot (mode : Mode) (setup : Option Meter) (w : World) : Worker :=
  match mode, setup with
  | .full, _ => {phase := .active .full, world := w}
  | .restricted, none => {phase := .stopped isolationExit, world := w}
  | .restricted, some initial =>
    if initial.live > memory then {phase := .stopped memoryExit, world := w}
    else if initial.cpu ≥ cpuLimit then {phase := .stopped cpuExit, world := w}
    else {phase := .active .restricted, world := w, meter := initial}

/-- A denied request may be caught. Even allowing arbitrary subsequent
events cannot restore authority or refill the worker's budget. -/
def deliver (s : Worker) : Operation → Worker
  | .request q => {s with world := (EditorConsole.handler q s.world).2}
  | .loadModule name =>
    if name ∈ embedded then {s with modules := name :: s.modules} else s
  | .reset | .compute => s
  | .terminate code => {s with phase := .stopped code}
  | .sample footprint =>
    let code := sampleStatus footprint s.meter.cpu
    if code = 0 then s else {s with phase := .stopped code}

/-- The trusted route is deliberately capable of file and process effects.
No assumptions on the behavior of a trusted worker enter restricted safety. -/
def step (s : Worker) (e : Event) : Worker :=
  match s.phase with
  | .stopped _ => s
  | .active .full =>
    match e.op with
    | .request q => {s with world := (handle q s.world).2}
    | .loadModule name => {s with modules := name :: s.modules}
    | .terminate code => {s with phase := .stopped code}
    | _ => s
  | .active .restricted =>
    match debit s.meter e.cost with
    | .error code => {s with phase := .stopped code}
    | .ok m => deliver {s with meter := m} e.op

def runEvents (s : Worker) (events : List Event) := events.foldl step s

structure Safe (before : World) (s : Worker) : Prop where
  restricted : s.phase ≠ .active .full
  limits : Within s.meter
  protectedDevices : EditorConsole.protectedState s.world.toDevices =
    EditorConsole.protectedState before.toDevices
  imports : ∀ name ∈ s.modules, name ∈ embedded
  authorized : ∃ added, s.world.requests = before.requests ++ added ∧
    ∀ q ∈ added, q.effect ∈ EditorConsole.console

theorem boot_safe (w : World) (setup : Option Meter) : Safe w (boot .restricted setup w) := by
  have empty : Within {} := by unfold Within; decide
  cases setup with
  | none => exact ⟨by simp [boot], empty, rfl, by simp [boot], [], by simp [boot]⟩
  | some m =>
    simp only [boot]
    split
    · exact ⟨by simp, empty, rfl, by simp, [], by simp⟩
    split
    · exact ⟨by simp, empty, rfl, by simp, [], by simp⟩
    · exact ⟨by simp, ⟨by dsimp; omega, by dsimp; omega⟩, rfl, by simp, [], by simp⟩

theorem Safe.stop {w s} (h : Safe w s) (code : Nat) :
    Safe w {s with phase := .stopped code} :=
  ⟨by simp, h.limits, h.protectedDevices, h.imports, h.authorized⟩

theorem deliver_safe {w s} (h : Safe w s) (op : Operation) : Safe w (deliver s op) := by
  cases op with
  | compute | reset => exact h
  | terminate code => exact h.stop code
  | sample bytes =>
    simp only [deliver]
    split
    · exact h
    · exact h.stop _
  | loadModule name =>
    simp only [deliver]
    split
    next allowed =>
      refine ⟨h.restricted, h.limits, h.protectedDevices, ?_, h.authorized⟩
      simp only [List.forall_mem_cons]
      exact ⟨allowed, h.imports⟩
    · exact h
  | request q =>
    refine ⟨h.restricted, h.limits, ?_, h.imports, ?_⟩
    · exact (EditorConsole.dispatch_protected _ s.world.toDevices q).trans h.protectedDevices
    · obtain ⟨added, log, safe⟩ := h.authorized
      by_cases yes : EditorConsole.permits q = true
      · refine ⟨added ++ [q], by simp [deliver, EditorConsole.handler, yes, log], ?_⟩
        intro r mem
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with hr | rfl
        · exact safe r hr
        · exact (EditorConsole.permits_iff _).mp yes
      · exact ⟨added, by simp [deliver, EditorConsole.handler, yes, log], safe⟩

theorem step_safe {w s} (h : Safe w s) (e : Event) : Safe w (step s e) := by
  unfold step
  cases phase : s.phase with
  | stopped => exact h
  | active mode =>
    cases mode with
    | full => exact (h.restricted phase).elim
    | restricted =>
      cases cost : debit s.meter e.cost with
      | error code => exact h.stop code
      | ok m =>
        have bounded := ((debit_iff _ _ _ h.limits).mp cost).2.2
        exact deliver_safe (s := {s with phase := .active .restricted, meter := m})
          ⟨by simp, bounded, h.protectedDevices, h.imports, h.authorized⟩ e.op

theorem run_safe {w s} (h : Safe w s) (events : List Event) : Safe w (runEvents s events) := by
  induction events generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih (step_safe h e)

theorem stopped {s : Worker} {code : Nat} (halted : s.phase = .stopped code)
    (events : List Event) : runEvents s events = s := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    change runEvents (step s e) rest = s
    have unchanged : step s e = s := by simp [step, halted]
    rw [unchanged, ih]

/-- Reject the entire operation that exceeds a quota. No later command,
including a reset or a fresh input line, can revive the worker. -/
theorem rejected {s : Worker} {e : Event} {code : Nat}
    (active : s.phase = .active .restricted) (fail : debit s.meter e.cost = .error code)
    (tail : List Event) :
    runEvents s (e :: tail) = {s with phase := .stopped code} := by
  change runEvents (step s e) tail = _
  have first : step s e = {s with phase := .stopped code} := by simp [step, active, fail]
  rw [first]
  exact stopped rfl tail

theorem cpu_stop {s : Worker} {e : Event} (active : s.phase = .active .restricted)
    (valid : e.cost.old ≤ s.meter.live) (expired : cpuLimit ≤ s.meter.cpu + e.cost.cpu)
    (tail : List Event) :
    runEvents s (e :: tail) = {s with phase := .stopped cpuExit} :=
  rejected active (by simp [debit, Nat.not_lt_of_ge valid, expired]) tail

theorem memory_stop {s : Worker} {e : Event} (active : s.phase = .active .restricted)
    (ok : Within s.meter) (held : e.cost.old ≤ s.meter.live)
    (remaining : s.meter.cpu + e.cost.cpu < cpuLimit)
    (tooBig : memory < s.meter.live - e.cost.old + e.cost.newSize)
    (tail : List Event) :
    runEvents s (e :: tail) = {s with phase := .stopped memoryExit} := by
  have no := mt (resize_iff _ _ _ held ok.2).mp (Nat.not_le_of_lt tooBig)
  exact rejected active (by simp [debit, Nat.not_lt_of_ge held, Nat.not_le_of_lt remaining, no]) tail

private theorem deliver_meter (s : Worker) (op : Operation) : (deliver s op).meter = s.meter := by
  cases op <;> simp only [deliver] <;> first | rfl | split <;> rfl

/-- Link accounting to the worker. Every event in a prefix that leaves
the worker active has been charged exactly once, even across resets. -/
theorem charged {w : World} {s : Worker} (safe : Safe w s) (events : List Event)
    (running : (runEvents s events).phase = .active .restricted) :
    account s.meter (events.map Event.cost) = .ok (runEvents s events).meter := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change (runEvents (step s e) rest).phase = _ at running
    cases ph : s.phase with
    | stopped code =>
      have unchanged : runEvents (step s e) rest = s := stopped ph (e :: rest)
      rw [unchanged, ph] at running
      contradiction
    | active mode =>
      cases mode with
      | full => exact (safe.restricted ph).elim
      | restricted =>
        cases bill : debit s.meter e.cost with
        | error code =>
          have halted := rejected ph bill rest
          change (runEvents s (e :: rest)).phase = _ at running
          rw [halted] at running
          contradiction
        | ok m =>
          have tail := ih (step_safe safe e) running
          have balance : (step s e).meter = m := by simp [step, ph, bill, deliver_meter]
          rw [balance] at tail
          simp only [List.map_cons, account, bill]
          exact tail

/-- For arbitrary event streams this is a safety theorem at *every* finite
prefix. The restricted mode is selected by the embedded controller. -/
theorem restricted_run (dirty running inputOpen confirmed unchanged : Bool)
    (mode : Mode) (selected : mode ∈ launches "run" dirty running inputOpen confirmed unchanged)
    (setup : Option Meter) (w : World) (events : List Event) :
    Safe w (runEvents (boot mode setup w) events) := by
  rw [EditorLaunch.run, List.mem_singleton] at selected
  subst mode
  exact run_safe (boot_safe w setup) events

/-- The worker exits before even a console write. A stale approval and
arbitrary intervening edits do not trigger a full-access retry. -/
theorem init_failure (w : World) (events : List Event)
    (dirty running inputOpen confirmed unchanged : Bool)
    (dirty' running' inputOpen' confirmed' unchanged' : Bool) :
    let initial := launches "run" dirty running inputOpen confirmed unchanged
    let retry := launches "failed" dirty' running' inputOpen' confirmed' unchanged'
    initial = [.restricted] ∧ retry = [] ∧
    (initial ++ retry).map (fun mode => runEvents (boot mode none w) events) =
      [{ phase := .stopped 125, world := w }] := by
  dsimp only
  rw [EditorLaunch.run, EditorLaunch.failed]
  exact ⟨rfl, rfl, congrArg (fun s => [s]) (stopped (s := boot .restricted none w)
    (code := isolationExit) rfl events)⟩

/-- The concrete numerical conclusion requires coverage of the interval
being checked. CPU debits must cover real CPU time, and additions minus
valid releases must cover live memory, including the initial balance.
No hypothesis here bounds either measurement by the configured limit. -/
theorem measured_prefix (w : World) (start : Meter) (events : List Event)
    (initial : Within start)
    (running : (runEvents (boot .restricted (some start) w) events).phase = .active .restricted)
    (cpuNs liveBytes : Nat)
    (timeCovered : cpuNs ≤ start.cpu + (events.map fun e => e.cost.cpu).sum)
    (spaceCovered : liveBytes + (events.map fun e => e.cost.old).sum ≤
      start.live + (events.map fun e => e.cost.newSize).sum) :
    cpuNs < 5000000000 ∧ liveBytes ≤ 268435456 := by
  have init : (boot .restricted (some start) w).meter = start := by
    simp [boot, Nat.not_lt_of_ge initial.2, Nat.not_le_of_lt initial.1]
  have paid := charged (boot_safe _ _) events running
  rw [init] at paid
  obtain ⟨bound, cpu, space⟩ := conserved _ _ _ initial paid
  simp only [List.map_map, Function.comp_def] at cpu space
  unfold Within at bound
  change cpuNs < cpuLimit ∧ liveBytes ≤ memory
  omega

/-- A missing or excessive native footprint measurement halts the worker
before it can process anything else, even with no clock charge. -/
theorem watchdog_stop (s : Worker) (active : s.phase = .active .restricted)
    (bounded : Within s.meter) (footprint : Nat)
    (bad : footprint = 0 ∨ footprint > memory) (events : List Event) :
    runEvents s ({op := .sample footprint} :: events) =
      {s with phase := .stopped (sampleStatus footprint s.meter.cpu)} := by
  have code : sampleStatus footprint s.meter.cpu ≠ 0 := by
    intro ok
    have good := (sample_ok ..).mp ok
    omega
  have charge : debit s.meter {} = .ok s.meter :=
    (debit_iff _ _ _ bounded).mpr ⟨Nat.zero_le _, by simp [next], bounded⟩
  have first : step s {op := .sample footprint} =
      {s with phase := .stopped (sampleStatus footprint s.meter.cpu)} := by
    simp [step, active, charge, deliver, code]
  change runEvents (step s _) events = _
  rw [first]
  exact stopped rfl _

#print axioms measured_prefix
#print axioms watchdog_stop
#print axioms EditorBudget.checked_rust_policy
#print axioms EditorConsole.Source.adapter_bytes
#print axioms EditorConsole.noninterference
#print axioms EditorConsole.checked_writer
#print axioms restricted_run
#print axioms init_failure
#print axioms charged
#print axioms conserved
#print axioms cpu_stop
#print axioms memory_stop

end Risp.EditorSafety
