import HandlerValidation

/-!
The interpreter and target can use different host implementations. A host
relation need only cover requests in the checked row. This also lets a
caller hide unrelated resources, such as the initial disk and stdin of
an output-only program, while comparing the complete observable trace.
-/
namespace Risp.HandlerSimulation
open IOEffects (Handler Request Effect)
open EffectHandlers (Row Label)
open ContLinear (Report ControlObserver passive)
open DeepHandlers (Flow Visible observe report execute)
open HandlerValidation (check lookup effects hosts)
open HostEffects (World Devices Fault diskImage)

structure Compatible (row : Row) (rel : σ → τ → Prop)
    (left : Handler σ) (right : Handler τ)
    (lc : ControlObserver σ) (rc : ControlObserver τ) : Prop where
  host : ∀ (q : Request) a b, Label.host q.effect ∈ row → rel a b →
    (left q a).1 = (right q b).1 ∧ rel (left q a).2 (right q b).2
  control : ∀ e a b, rel a b → rel (lc e a) (rc e b)

structure Agree (rel : σ → τ → Prop) (x : Report σ) (y : Report τ) : Prop where
  events : x.events = y.events
  result : x.result = y.result
  next : x.nextId = y.nextId
  state : rel x.state y.state

private theorem Agree.prepend {rel : σ → τ → Prop} {x y} (h : Agree rel x y) (es) :
    Agree rel (x.prepend es) (y.prepend es) :=
  ⟨congrArg (es ++ ·) h.events, h.result, h.next, h.state⟩

variable {row : Row} {rel : σ → τ → Prop}
  {left : Handler σ} {right : Handler τ}
  {lc : ControlObserver σ} {rc : ControlObserver τ}

/-- Control hooks can influence future host replies. A failed request can
also change both host states. The relation must survive both transitions. -/
theorem simulate (ok : Compatible row rel left right lc rc)
    (t : Flow 0 n) (visible : Visible row t) (stack : List Nat) (next : Nat)
    {a b} (init : rel a b) :
    Agree rel (observe left t stack next a lc) (observe right t stack next b rc) := by
  induction t generalizing stack next a b with
  | done | failed | cutoff | request => exact ⟨rfl,rfl,rfl,init⟩
  | ask q send site ih =>
    obtain ⟨eq,step⟩ := ok.host q a b visible.1 init
    cases l : left q a with
    | mk x a' =>
      cases r : right q b with
      | mk y b' =>
        simp only [l,r] at eq step
        subst y
        cases x with
        | error msg =>
          simp only [observe,l,r]
          exact ⟨rfl,rfl,rfl,step⟩
        | ok v =>
          simp only [observe,l,r]
          exact (ih v (visible.2 v) stack next step).prepend _
  | create site rest ih =>
    simp only [observe]
    split
    · exact (ih visible _ _ (ok.control _ _ _ init)).prepend _
    · exact ⟨rfl,rfl,rfl,init⟩
  | transfer site v rest ih =>
    cases stack with
    | nil => exact ⟨rfl,rfl,rfl,init⟩
    | cons id tail =>
      simp only [observe]
      exact (ih visible tail next (ok.control (.resume id) _ _ init)).prepend _

private theorem host_row (e : HandlerExtension.Entry) : e.row ⊆ (hosts e).map Label.host := by
  intro label mem
  cases label with
  | operation key => exact False.elim (e.closed key mem)
  | host op => exact List.mem_map_of_mem (by simp [hosts,mem])

theorem checked_simulation {kind src rust m name stage e}
    (accepted : check kind src rust = .ok m) (selected : lookup m name stage = .ok e)
    (x y : String) (ops : List Effect) (inferred : effects src name stage = .ok ops)
    (ok : Compatible (ops.map Label.host) rel left right lc rc)
    {a b} (init : rel a b) :
    Agree rel (report left (e.source x y) a lc)
      (report right (execute 0 (e.program x y)) b rc) := by
  obtain ⟨_,_,row,_,_⟩ := HandlerValidation.checked_execution accepted selected x y left a lc
  rw [row] at inferred
  cases inferred
  rw [← e.correspondence, DeepHandlers.lowering_correct]
  exact simulate ok _ ((DeepHandlers.row_sound _ _ _ (e.admits x y)).weaken (host_row e)) [] 0 init

/-- Recursive entries need agreement only on effects that escape the
whole group. This holds at cutoff and after a failed request as well. -/
theorem recursive_simulation {kind src rust m name e}
    (accepted : check kind src rust = .ok m) (selected : lookup m name 0 = .ok e)
    (available : e.family.isSome = true) (args : List IOCompiler.Val) (depth : Nat)
    (ops : List Effect) (inferred : effects src name 0 = .ok ops)
    (ok : Compatible (ops.map Label.host) rel left right lc rc)
    {a b} (init : rel a b) :
    let f := e.family.get available
    Agree rel (report left (f.source args depth) a lc)
      (report right (execute 0 (f.program args depth)) b rc) := by
  intro f
  obtain ⟨_,_,row,_,_⟩ :=
    HandlerValidation.checked_recursive accepted selected available args left a lc
  rw [row] at inferred
  cases inferred
  rw [← f.correct, DeepHandlers.lowering_correct]
  exact simulate ok _ ((DeepHandlers.row_sound _ _ _ (f.admits args depth)).weaken
    (host_row e)) [] 0 init

/-- Public observations for two runs of an output-only program.
The initial disks, input buffers and all other device settings may differ. -/
def Public (a b : World) : Prop :=
  a.schedule = b.schedule ∧ a.stdout = b.stdout ∧ a.stderr = b.stderr

def Unchanged (initial : World) (now : Devices) : Prop :=
  diskImage now = diskImage initial.toDevices ∧ now.stdin = initial.stdin ∧
    now.stdinChunks = initial.stdinChunks

def Outputs (x y a b : World) : Prop :=
  Public a b ∧ Unchanged x a.toDevices ∧ Unchanged y b.toDevices

private def DevicePair (x y : World) (a b : Devices) : Prop :=
  a.stdout = b.stdout ∧ a.stderr = b.stderr ∧ Unchanged x a ∧ Unchanged y b

private theorem output_response (q : Request) (only : q.effect ∈ [Effect.print, .eprint])
    (fault : Option Fault) (x y : World) (a b : Devices) (same : DevicePair x y a b) :
    (HostEffects.respond q a fault).1 = (HostEffects.respond q b fault).1 ∧
    DevicePair x y (HostEffects.respond q a fault).2 (HostEffects.respond q b fault).2 := by
  induction q with
  | attempt q ih =>
    obtain ⟨eq,rest⟩ := ih only
    exact ⟨congrArg Except.ok eq,rest⟩
  | _ =>
    simp [Request.effect] at only
    all_goals
      obtain ⟨out,err,da,db⟩ := same
      cases fault with
      | none => exact ⟨rfl, by simp [HostEffects.respond, HostEffects.service, out], by
          simp [HostEffects.respond, HostEffects.service, err], da, db⟩
      | some f =>
        cases f <;> refine ⟨rfl, ?_, ?_, da, db⟩ <;>
          first | exact out | exact err | exact congrArg (· ++ _) out | exact congrArg (· ++ _) err

private theorem output_compatible (x y : World) (ops : List Effect)
    (only : ops ⊆ [.print,.eprint]) :
    Compatible (ops.map Label.host) (Outputs x y)
      HostEffects.handle HostEffects.handle passive passive := by
  refine ⟨?_,fun _ _ _ h => h⟩
  intro q a b mem h
  obtain ⟨⟨schedule,out,err⟩,da,db⟩ := h
  have allowed : q.effect ∈ ops := by simpa using mem
  simp only [HostEffects.handle, schedule]
  let signal := (b.schedule.head?.getD {}).signal
  obtain ⟨eq,stdout,stderr,filesA,filesB⟩ := output_response q (only allowed)
    (b.schedule.head?.getD {}).fault x y
    {a.toDevices with pending := a.pending || signal}
    {b.toDevices with pending := b.pending || signal} ⟨out,err,da,db⟩
  exact ⟨eq, ⟨rfl, stdout, stderr⟩, filesA, filesB⟩

/-- Changing stdin or the filesystem cannot affect the result, control
trace or stream output when the checked row is contained in print/eprint.
Each run preserves its own disk image and input, even on partial writes. -/
theorem output_isolation {kind src rust m name stage e}
    (accepted : check kind src rust = .ok m) (selected : lookup m name stage = .ok e)
    (x y : String) (ops : List Effect) (inferred : effects src name stage = .ok ops)
    (only : ops ⊆ [.print,.eprint]) (a b : World) (same : Public a b) :
    Agree (Outputs a b) (report HostEffects.handle (e.source x y) a)
      (report HostEffects.handle (execute 0 (e.program x y)) b) :=
  checked_simulation accepted selected x y ops inferred (output_compatible a b ops only)
    ⟨same, ⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩⟩

theorem recursive_output_isolation {kind src rust m name e}
    (accepted : check kind src rust = .ok m) (selected : lookup m name 0 = .ok e)
    (available : e.family.isSome = true) (args : List IOCompiler.Val) (depth : Nat)
    (ops : List Effect) (inferred : effects src name 0 = .ok ops)
    (only : ops ⊆ [.print,.eprint]) (a b : World) (same : Public a b) :
    let f := e.family.get available
    Agree (Outputs a b) (report HostEffects.handle (f.source args depth) a)
      (report HostEffects.handle (execute 0 (f.program args depth)) b) :=
  recursive_simulation accepted selected available args depth ops inferred
    (output_compatible a b ops only) ⟨same, ⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩⟩

#print axioms recursive_simulation
#print axioms recursive_output_isolation
#print axioms checked_simulation
#print axioms output_isolation
end Risp.HandlerSimulation
