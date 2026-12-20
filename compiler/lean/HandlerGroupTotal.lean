import HandlerValidation
import HandlerTree

/-!
The default checker builds a certificate by well-founded descent. A
successful derivation reports its own stabilization point. An explicit
depth instead checks a requested finite approximation. Both modes cover
all possible replies, including arbitrary lines, files and signals.
-/
namespace Risp.HandlerGroup

open DeepHandlers (execute report)
open HandlerRecursion (Total)

/-- An explicit finite approximation can be checked independently of
the automatic ranking heuristic. Neither inspector uses a node budget. -/
def terminates {row} (f : HandlerExtension.Family row)
    (args : List IOCompiler.Val) (depth : Nat) : Bool :=
  finishes (execute 0 (f.program args depth)) || f.checkPaths args depth

def Evidence {row} (f : HandlerExtension.Family row) (args : List IOCompiler.Val) (d : Nat) :=
  f.derive args = some d ∨ terminates f args d = true

/-- A certificate rules out internal failure, unhandled requests and
cutoffs in both trees, for all sequences of successful host replies.
This only needs the family's correspondence, even before byte checking. -/
theorem certified_guard_free {row} (f : HandlerExtension.Family row)
    (args : List IOCompiler.Val) (depth : Nat)
    (cert : Evidence f args depth) :
    GuardFree (f.source args depth) ∧ GuardFree (execute 0 (f.program args depth)) := by
  have eq := congrArg (fun t : DeepHandlers.Flow 0 0 => GuardFree t) (f.correct args depth)
  rcases cert with descent | explicit
  · have safe := f.derived args depth descent
    exact ⟨safe, eq.mpr safe⟩
  rcases Bool.or_eq_true_iff.mp explicit with concrete | abstracted
  · have safe := finishes_guard_free concrete
    exact ⟨eq.mp safe, safe⟩
  · have safe := f.covers args depth abstracted
    exact ⟨safe, eq.mpr safe⟩

/-- Refinement can only fill holes. Once no holes remain, it preserves
even the parts of the tree that a particular host might never visit. -/
theorem total_fixed {t u : DeepHandlers.Flow d n} (refines : HandlerRecursion.Refines t u)
    (complete : Total t) : u = t := by
  induction refines with
  | done | failed => rfl
  | cutoff => contradiction
  | ask _ ih | request _ ih =>
    have same := funext fun r => ih r (complete r)
    rw [same]
  | create _ ih | transfer _ ih => rw [ih complete]

/-- For every larger depth both execution trees are equal to the
certified source tree. In particular neither analysis guard can fail
on any supported branch, regardless of how the observer chooses replies. -/
theorem certified_trees {row} (f : HandlerExtension.Family row)
    (args : List IOCompiler.Val) (depth : Nat)
    (cert : Evidence f args depth) :
    GuardFree (f.source args depth) ∧ ∀ larger, depth ≤ larger →
      f.source args larger = f.source args depth ∧
      execute 0 (f.program args larger) = f.source args depth := by
  have safe := (certified_guard_free f args depth cert).1
  refine ⟨safe, ?_⟩
  intro larger le
  have fixed := total_fixed (f.refines args depth larger le) safe.total
  exact ⟨fixed, (f.correct args larger).trans fixed⟩

/-- The compiled certificate at one depth gives a common completed report
at every greater or equal depth, for the lexical and linked programs.
The report includes the entire trace, state, and next continuation ID. -/
theorem checked_termination {kind src rust m name e}
    (ok : HandlerValidation.check kind src rust = .ok m)
    (selected : HandlerValidation.lookup m name 0 = .ok e)
    (available : e.family.isSome = true) (args : List IOCompiler.Val) (depth : Nat)
    (cert : Evidence (e.family.get available) args depth)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    let f := e.family.get available
    ∃ r : ContLinear.Report σ, (∃ result, r.result = some result) ∧
      ∀ larger, depth ≤ larger →
        report host (f.source args larger) s control = r ∧
        report host (execute 0 (f.program args larger)) s control = r := by
  intro f
  obtain ⟨_, _, _, _, agree⟩ :=
    HandlerValidation.checked_recursive ok selected available args host s control
  have done : (report host (f.source args depth) s control).result ≠ none := by
    exact (certified_guard_free f args depth cert).1.total.observe host [] 0 s control
  refine ⟨_, Option.ne_none_iff_exists'.mp done, ?_⟩
  intro larger le
  have fixed := ((agree.stable le).2 done).symm
  exact ⟨(congrFun agree.equal larger).trans fixed, fixed⟩

/-- The CLI constructs this evidence for the exact bytes, selected entry,
decoded values and stabilization point before it can report success. -/
structure Certificate (src rust : ByteArray) (name : String) (depth : Nat) where
  checked : HandlerExtension.CheckedModule
  entry : HandlerExtension.Entry
  args : List IOCompiler.Val
  bytes : HandlerValidation.check .module src rust = .ok checked
  selected : HandlerValidation.lookup checked name 0 = .ok entry
  available : entry.family.isSome = true
  complete : Evidence (entry.family.get available) args depth

/-- Full tree equality is independent of the observer. Every host also
obtains a completed report, including when a request fails. -/
theorem Certificate.sound {src rust name depth} (c : Certificate src rust name depth)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    let f := c.entry.family.get c.available
    let tree := f.source c.args depth
    GuardFree tree ∧ (report host tree s control).result ≠ none ∧
      ∀ larger, depth ≤ larger →
        f.source c.args larger = tree ∧ execute 0 (f.program c.args larger) = tree := by
  intro f tree
  have fixed := certified_trees f c.args depth c.complete
  obtain ⟨_, ⟨_, result⟩, same⟩ :=
    checked_termination c.bytes c.selected c.available c.args depth c.complete host s control
  refine ⟨fixed.1, ?_, fixed.2⟩
  change (report host (f.source c.args depth) s control).result ≠ none
  rw [(same depth (Nat.le_refl depth)).1, result]
  exact Option.some_ne_none _

/-- The two concrete observations finish and agree, even at different
depths. Every host and initial state is allowed. In particular each call
to read-line or read-file can yield an independently chosen String.
Only the real events, never the abstract choices, appear in this report. -/
theorem Certificate.all_inputs {src rust name depth} (c : Certificate src rust name depth)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ)
    {a b : Nat} (da : depth ≤ a) (db : depth ≤ b) :
    let f := c.entry.family.get c.available
    let i := report host (f.source c.args a) s control
    let t := report host (execute 0 (f.program c.args b)) s control
    i.result ≠ none ∧ t.result ≠ none ∧ i = t ∧
      (∀ id, ContLinear.Usage id t) ∧
      (∀ q site reply, ContLinear.Event.host q site reply ∈ t.events →
        q.effect ∈ HandlerValidation.hosts c.entry) := by
  intro f i t
  obtain ⟨_, done, fixed⟩ := c.sound host s control
  have left : i = report host (f.source c.args depth) s control :=
    congrArg (fun x => report host x s control) (fixed a da).1
  have right : t = report host (f.source c.args depth) s control :=
    congrArg (fun x => report host x s control) (fixed b db).2
  obtain ⟨_, _, _, _, agree⟩ :=
    HandlerValidation.checked_recursive c.bytes c.selected c.available c.args host s control
  refine ⟨left.symm ▸ done, right.symm ▸ done, left.trans right.symm, agree.usage b, ?_⟩
  exact (agree.safe t.events (.inr ⟨b, List.prefix_refl _⟩)).1

/-- A finite observation witnesses a complete run precisely when it
contains a result. Both normal returns and host errors are terminal. -/
def Completes (run : Nat → ContLinear.Report σ) (r : ContLinear.Report σ) : Prop :=
  r.result ≠ none ∧ ∃ i, run i = r

/-- The observable semantics of a certified entry has one complete
outcome. Neither the caller nor the host supplies an execution depth.
Even a shallower preview which already returned must agree with it. -/
theorem Certificate.unbounded {src rust name depth} (c : Certificate src rust name depth)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    let f := c.entry.family.get c.available
    let direct := fun i => report host (f.source c.args i) s control
    let compiled := fun i => report host (execute 0 (f.program c.args i)) s control
    ∃ r, Completes direct r ∧ Completes compiled r ∧
      (∀ q, Completes direct q ∨ Completes compiled q → q = r) ∧
      (∀ id, ContLinear.Usage id r) ∧
      (∀ q site reply, ContLinear.Event.host q site reply ∈ r.events →
        q.effect ∈ HandlerValidation.hosts c.entry) := by
  intro f direct compiled
  obtain ⟨left, right, same, usage, safe⟩ :=
    c.all_inputs host s control (Nat.le_refl depth) (Nat.le_refl depth)
  obtain ⟨_, _, _, _, agree⟩ :=
    HandlerValidation.checked_recursive c.bytes c.selected c.available c.args host s control
  refine ⟨compiled depth, ⟨right, depth, same⟩, ⟨right, depth, rfl⟩, ?_, usage, safe⟩
  rintro q (⟨done, i, rfl⟩ | ⟨done, i, rfl⟩)
  · exact agree.unique (a := i) (b := depth) done right
  · exact (agree.unique (a := depth) (b := i) left done).symm.trans same

/-- For arbitrary files, input bytes, signals and faults, the complete
event stream includes the same token IDs, transfer values and I/O replies.
The state comparison includes partially written files and unread bytes. -/
theorem Certificate.world {src rust name depth} (c : Certificate src rust name depth)
    (w : HostEffects.World) {a b : Nat} (da : depth ≤ a) (db : depth ≤ b) :
    let f := c.entry.family.get c.available
    let i := report HostEffects.handle (f.source c.args a) w
    let t := report HostEffects.handle (execute 0 (f.program c.args b)) w
    i.result ≠ none ∧ i.result = t.result ∧ i.events = t.events ∧ i.nextId = t.nextId ∧
    i.state.stdout = t.state.stdout ∧ i.state.stderr = t.state.stderr ∧
    i.state.stdin = t.state.stdin ∧ i.state.files = t.state.files ∧ i.state = t.state := by
  intro f i t
  obtain ⟨done, _, same, _⟩ := c.all_inputs HostEffects.handle w ContLinear.passive da db
  have eq : i = t := same
  rw [← eq]
  exact ⟨done,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms Certificate.all_inputs
#print axioms Certificate.unbounded
#print axioms Certificate.world
#print axioms Certificate.sound
#print axioms finishes_total
#print axioms certified_guard_free
#print axioms certified_trees
#print axioms checked_termination
end Risp.HandlerGroup
