import HandlerCounts
import HandlerCallbacks
import HandlerRoundTrip
import HandlerNested
import HandlerGroupValidation

/-! Translation validation at the byte boundary. The input to the validator is
the original program and a candidate translation. No execution trace, effect
annotation or type information is accepted from the compiler. A target is
assigned the stack semantics only after the complete rendering matches. -/
namespace Risp.HandlerValidation

open HandlerExtension (CheckedModule Entry)
open HandlerArtifact (Artifact)
open EffectHandlers (Label Permitted)
open ContLinear (ControlObserver Report Event Usage)
open DeepHandlers (execute interpret report Resolved)

private def tailModule (m : HandlerArtifact.Module) : Except String CheckedModule := do
  if h : m.entries.all HandlerArtifact.hostsOnly = true then
    let entries : List Entry := m.entries.attach.map fun ⟨e,mem⟩ => {
      name := e.name
      takesArgument := e.pathParam
      source := fun path _ => interpret 0 (DeepHandlers.Tail.embed (e.program path))
      program := fun path _ => DeepHandlers.Tail.embed (e.program path)
      correspondence := fun _ _ => DeepHandlers.lowering_correct ..
      row := e.row
      admits := fun path _ => DeepHandlers.Tail.preserves_row _ _
        (HandlerArtifact.entry_admits e path)
      closed := HandlerArtifact.closed_entry (List.all_eq_true.mp h e mem) }
    return ⟨entries, fun kind => HandlerArtifact.render kind m⟩
  else throw "unhandled operation in entry"

/-- Each grammar consumes the whole file. Once one accepts, the validator
uses only its renderer. An artifact mismatch cannot try another grammar. -/
private def parse (forms : List IOReader.Tree) : Except String CheckedModule :=
  match HandlerArtifact.prepareForms forms with
  | .ok m => tailModule m
  | .error tailError =>
    match HandlerCounts.prepare forms with
    | .ok m => .ok m
    | .error countsError =>
      match HandlerCallbacks.prepare forms with
      | .ok m => .ok m
      | .error callbackError =>
        match HandlerRoundTrip.prepare forms with
        | .ok m => .ok m
        | .error combinedError =>
          match HandlerNested.prepare forms with
          | .ok m => .ok m
          | .error nestedError =>
            match HandlerGroup.prepare forms with
            | .ok m => .ok m
            | .error recError =>
              .error (String.intercalate "\n" [
                s!"tail handler: {tailError}", s!"answer handler: {countsError}",
                s!"callback factory: {callbackError}", s!"callback with suffix: {combinedError}",
                s!"nested handler: {nestedError}", s!"recursive group: {recError}"])

def prepare (src : ByteArray) : Except String CheckedModule := do
  let m ← parse (← HandlerExtension.readForms src)
  let keys := m.entries.map fun e => (e.name, e.stage)
  unless !keys.isEmpty && keys.eraseDups.length == keys.length do
    throw "missing or duplicate checked entry and stage"
  return m

def lookup (m : CheckedModule) (name : String) (stage : Nat) : Except String Entry := do
  let some e := m.entries.find? (fun e => e.name == name && e.stage == stage)
    | throw s!"no checked handler entry {name} at stage {stage}"
  return e

def hosts (e : Entry) : List IOEffects.Effect :=
  IOEffects.Effect.all.filter fun op => decide (Label.host op ∈ e.row)

def effects (src : ByteArray) (name : String) (stage : Nat := 0) :
    Except String (List IOEffects.Effect) := do
  let m ← prepare src
  return hosts (← lookup m name stage)

def check (kind : Artifact) (src rust : ByteArray) : Except String CheckedModule := do
  let m ← prepare src
  let expected ← m.render kind
  unless expected.toUTF8 = rust do throw "Rust differs from checked handler translation"
  return m

theorem checked {kind src rust m} (ok : check kind src rust = .ok m) :
    prepare src = .ok m ∧ ∃ text, m.render kind = .ok text ∧ text.toUTF8 = rust := by
  cases prep : prepare src with
  | error err => simp [check, prep, bind, Except.bind] at ok
  | ok p =>
    cases code : p.render kind with
    | error err => simp [check, prep, code, bind, Except.bind] at ok
    | ok text =>
      by_cases eq : text.toByteArray = rust
      · simp [check, prep, code, eq, bind, Except.bind, pure, Except.pure] at ok
        subst m
        exact ⟨rfl, text, code, eq⟩
      · simp [check, prep, code, eq, bind, Except.bind, throw] at ok

/-- For arbitrary inputs and a shared host, even if the control observer
changes future host replies. Report equality includes transfer identities
and values, host arguments, replies, failure positions and final state. -/
theorem checked_execution {kind src rust m name stage e}
    (ok : check kind src rust = .ok m) (selected : lookup m name stage = .ok e)
    (a b : String) (host : IOEffects.Handler σ) (s : σ) (control : ControlObserver σ) :
    let p := e.program a b
    let r := report host (execute 0 p) s control
    prepare src = .ok m ∧ (∃ text, m.render kind = .ok text ∧ text.toUTF8 = rust) ∧
    effects src name stage = .ok (hosts e) ∧
    Resolved (execute 0 p) ∧ Resolved (e.source a b) ∧
    r = report host (e.source a b) s control ∧
    (∀ event ∈ r.events, Permitted e.row event) ∧ ∀ id, Usage id r := by
  obtain ⟨source,rendered⟩ := checked ok
  obtain ⟨resolved,_,_,bound,usage⟩ :=
    DeepHandlers.handled_execution _ _ (e.admits a b) e.closed host s control
  refine ⟨source, rendered, ?_, resolved, ?_, ?_, bound, usage⟩
  · simp [effects, source, selected, bind, Except.bind, pure, Except.pure]
  · rw [← e.correspondence a b]
    exact resolved
  · rw [← e.correspondence a b]

/-- The independently inferred row printed by the CLI bounds both engines,
including a request whose host reply is a failure. -/
theorem checked_effects {kind src rust m name stage e}
    (ok : check kind src rust = .ok m) (selected : lookup m name stage = .ok e)
    (a b : String) (host : IOEffects.Handler σ) (s : σ) (control : ControlObserver σ) :
    let p := e.program a b
    effects src name stage = .ok (hosts e) ∧
    ∀ q site reply, Event.host q site reply ∈ (report host (execute 0 p) s control).events ∨
      Event.host q site reply ∈ (report host (e.source a b) s control).events →
      q.effect ∈ hosts e := by
  obtain ⟨_,_,row,_,_,agree,bound,_⟩ := checked_execution ok selected a b host s control
  refine ⟨row, ?_⟩
  intro q site reply hit
  rw [← agree, or_self] at hit
  have mem : Label.host q.effect ∈ e.row := bound _ hit
  simp [hosts,mem]

/-- Equality for the concrete virtual host, including arbitrary initial
files, input, signal schedule and injected failures or partial writes. -/
theorem checked_world {kind src rust m name stage e}
    (ok : check kind src rust = .ok m) (selected : lookup m name stage = .ok e)
    (a b : String) (w : HostEffects.World) :
    let p := e.program a b
    let t := report HostEffects.handle (execute 0 p) w
    let i := report HostEffects.handle (e.source a b) w
    t.events = i.events ∧ t.result = i.result ∧ t.nextId = i.nextId ∧
    t.state.stdout = i.state.stdout ∧ t.state.stderr = i.state.stderr ∧
    t.state.stdin = i.state.stdin ∧ t.state.files = i.state.files ∧ t.state = i.state := by
  obtain ⟨_,_,_,_,_,agree,_,_⟩ := checked_execution ok selected a b HostEffects.handle w ContLinear.passive
  simp only [agree, and_self]

/-- An arbitrary prefix can contain at most one resumption. Successful
termination requires one for each token created in that execution. -/
theorem checked_linearity {kind src rust m name stage e}
    (ok : check kind src rust = .ok m) (selected : lookup m name stage = .ok e)
    (a b : String) (host : IOEffects.Handler σ) (s : σ) (control : ControlObserver σ)
    (id : Nat) :
    let p := e.program a b
    let r := report host (execute 0 p) s control
    r = report host (e.source a b) s control ∧
    (∀ es, es.IsPrefix r.events → ContLinear.resumes id es ≤ 1) ∧
    (∀ v, r.result = some (.ok v) → 0 < ContLinear.creates id r.events →
      ContLinear.creates id r.events = 1 ∧ ContLinear.resumes id r.events = 1) := by
  obtain ⟨_,_,_,_,_,agree,_,_⟩ := checked_execution ok selected a b host s control
  exact ⟨agree, fun es h => DeepHandlers.prefix_linearity _ host s control es h id,
    DeepHandlers.normal_linearity _ host s control id⟩

open HandlerRecursion (Extends Observed)

/-- The observations include both control and host events. A completed
report includes its result (success or failure), next token ID and state.
There is no assumption of termination or of a common depth budget. -/
structure Agreement (e : Entry) (direct compiled : Nat → Report σ) : Prop where
  equal : direct = compiled
  stable : ∀ {a b}, a ≤ b → Extends (direct a) (compiled b)
  unique : ∀ {a b}, (direct a).result ≠ none → (compiled b).result ≠ none →
    direct a = compiled b
  observations : ∀ es, Observed direct es ↔ Observed compiled es
  safe : ∀ es, Observed direct es ∨ Observed compiled es →
    (∀ q site reply, Event.host q site reply ∈ es → q.effect ∈ hosts e) ∧
    (∀ id, ContLinear.resumes id es ≤ 1)
  usage : ∀ depth id, Usage id (compiled depth)

/-- All-depth agreement for a selected recursive entry of an accepted
module or script. `HandlerGroup.prepared` supplies the family witness for
every entry exported by the recursive grammar. -/
theorem checked_recursive {kind src rust m name e}
    (ok : check kind src rust = .ok m) (selected : lookup m name 0 = .ok e)
    (available : e.family.isSome = true) (args : List IOCompiler.Val)
    (host : IOEffects.Handler σ) (s : σ) (control : ControlObserver σ) :
    let f := e.family.get available
    let direct := fun depth => report host (f.source args depth) s control
    let compiled := fun depth => report host (execute 0 (f.program args depth)) s control
    prepare src = .ok m ∧ (∃ text, m.render kind = .ok text ∧ text.toUTF8 = rust) ∧
    effects src name 0 = .ok (hosts e) ∧
    (∀ depth, Resolved (f.source args depth) ∧ Resolved (execute 0 (f.program args depth))) ∧
    Agreement e direct compiled := by
  intro f direct compiled
  obtain ⟨source,rendered⟩ := checked ok
  have handled := fun depth => DeepHandlers.handled_execution _ _
    (f.admits args depth) e.closed host s control
  have eq : direct = compiled := by
    funext depth
    simp only [direct, compiled, f.correct]
  have stable : ∀ {a b}, a ≤ b → Extends (direct a) (direct b) :=
    fun {a b} le => (f.refines args a b le).observe host [] 0 s control
  refine ⟨source, rendered, ?_, ?_, eq, ?_, ?_, ?_, ?_, ?_⟩
  · simp [effects, source, selected, bind, Except.bind, pure, Except.pure]
  · intro depth
    have resolved := (handled depth).1
    exact ⟨f.correct args depth ▸ resolved, resolved⟩
  · rw [← eq]
    exact stable
  · rw [← eq]
    intro a b left right
    rcases Nat.le_total a b with le | le
    · exact (stable le).2 left
    · exact ((stable le).2 right).symm
  · intro es
    rw [eq]
  · intro es seen
    rw [eq, or_self] at seen
    obtain ⟨depth, pre⟩ := seen
    obtain ⟨_,_,_,bound,_⟩ := handled depth
    refine ⟨?_, DeepHandlers.prefix_linearity _ host s control es pre⟩
    intro q site reply hit
    have mem : Label.host q.effect ∈ e.row := bound _ (pre.subset hit)
    simp [hosts, mem]
  · intro depth
    exact (handled depth).2.2.2.2

/-- Even at different depths, completed runs have the same file map,
stream bytes, unread input and signal state. This includes failed runs. -/
theorem checked_recursive_world {kind src rust m name e}
    (ok : check kind src rust = .ok m) (selected : lookup m name 0 = .ok e)
    (available : e.family.isSome = true) (args : List IOCompiler.Val)
    (w : HostEffects.World) (a b : Nat) :
    let f := e.family.get available
    let i := report HostEffects.handle (f.source args a) w
    let t := report HostEffects.handle (execute 0 (f.program args b)) w
    i.result ≠ none → t.result ≠ none →
    i.events = t.events ∧ i.result = t.result ∧ i.nextId = t.nextId ∧
    i.state.stdout = t.state.stdout ∧ i.state.stderr = t.state.stderr ∧
    i.state.stdin = t.state.stdin ∧ i.state.files = t.state.files ∧ i.state = t.state := by
  intro f i t left right
  obtain ⟨_,_,_,_,agree⟩ :=
    checked_recursive ok selected available args HostEffects.handle w ContLinear.passive
  have eq : i = t := agree.unique (a := a) (b := b) left right
  simp only [eq, and_self]

/-- Specialize the byte theorem to the recursive grammar without any
premise about the selected callback, its effects or a depth bound.
The two reports use the recovered lexical definitions and the actual
linked group, including all lifted lambda bodies. -/
theorem checked_higher_order {kind src rust m name e forms}
    (ok : check kind src rust = .ok m) (selected : lookup m name 0 = .ok e)
    (parsed : HandlerExtension.readForms src = .ok forms)
    (group : HandlerGroup.prepare forms = .ok m) :
    ∃ (mod : HandlerGroup.Module) (sol : HandlerGroup.Solution mod)
      (closed : EffectHandlers.Closed sol.row),
      (do HandlerGroup.read (← HandlerExtension.readForms src)) = .ok mod ∧
      (∃ text, HandlerGroup.render kind mod = .ok text ∧ text.toUTF8 = rust) ∧
      e = sol.asEntry closed ∧ sol.graph.root.name = name ∧
      effects src name 0 = .ok (hosts e) ∧
      ∀ (args : List IOCompiler.Val) (host : IOEffects.Handler σ) (s : σ)
        (control : ControlObserver σ),
        let i := ((name,sol.graph.startKey.2),args)
        Agreement e
          (fun depth => report host
            (HandlerComposition.unfoldGroup sol.lexical depth i 0) s control)
          (fun depth => report host (execute 0 (HandlerRecursion.compile
            (HandlerComposition.lowerGroup sol.linked) depth i)) s control) := by
  have member : e ∈ m.entries ∧ e.name = name := by
    cases h : m.entries.find? (fun d => d.name == name && d.stage == 0) with
    | none => simp [lookup,h,throw] at selected
    | some d =>
      simp [lookup,h,pure,Except.pure] at selected
      subst d
      have hit := List.find?_some h
      simp at hit
      exact ⟨List.mem_of_find?_eq_some h,hit.1⟩
  obtain ⟨mod,sol,closed,read,rendered,entry⟩ := HandlerGroup.provenance group member.1
  obtain ⟨prep,text,code,bytes⟩ := checked ok
  rw [rendered] at code
  have named : sol.graph.root.name = name := by rw [← member.2,entry]; rfl
  refine ⟨mod,sol,closed,?_,⟨text,code,bytes⟩,entry,named,?_,?_⟩
  · simp [parsed, read, bind, Except.bind]
  · simp [effects, prep, selected, bind, Except.bind, pure, Except.pure]
  · intro args host s control
    subst e
    have agree := (checked_recursive ok selected rfl args host s control).2.2.2.2
    subst name
    exact agree

#print axioms checked_higher_order
#print axioms checked_recursive
#print axioms checked_recursive_world
#print axioms checked_execution
#print axioms checked_effects
#print axioms checked_world
#print axioms checked_linearity
end Risp.HandlerValidation
