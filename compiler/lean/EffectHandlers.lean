import ContLinearity
import HostEffects

/-!
One-shot, tail-resumptive effect handlers. The model starts after operand
evaluation and closure capture. An operation key is the qualified operation
name. Its argument list and the rest of the computation can depend on all
earlier replies. Recursion can be unfolded to any finite depth with a cutoff.

The source eliminates a handler by traversing the requests in its body. The
target makes no such traversal. It installs a frame and resolves operations
at the point of dispatch. Both produce the existing linear CPS behavior, so
the observations include fresh continuation IDs, failure and partial I/O.
This models the lowering rule, independently of parsing and Rust emission.
-/
namespace Risp.EffectHandlers
open IOCompiler IOEffects ContLinear

abbrev Select := String → Bool
abbrev Clauses (α : Type) := String → List Val → α

/-- A true index means the current path owns the clause's continuation.
Its only normal exit is a tail transfer. A forwarded continuation has the
same slot in the called body. A handle body has its own ordinary result,
which need not have the type returned by an operation. -/
inductive Program : Bool → Type where
  | done (value : Val) : Program false
  | resume (site : Nat) (value : Val) : Program true
  | failed (reason : String) : Program b
  | cutoff : Program b
  | ask (q : Request) (next : Reply q → Program b) (site : Option Nat := none) : Program b
  | perform (site : Nat) (key : String) (args : List Val) (next : Val → Program b) : Program b
  | handle (selects : Select) (clause : String → List Val → Program true)
      (body : Program false) (next : Val → Program b) : Program b

/-- In a source computation all handlers seen so far have been applied.
Operations still visible here are available to an enclosing handler. -/
inductive Pending : Bool → Type where
  | done (value : Val) : Pending false
  | resume (site : Nat) (value : Val) : Pending true
  | failed (reason : String) : Pending b
  | cutoff : Pending b
  | ask (q : Request) (next : Reply q → Pending b) (site : Option Nat) : Pending b
  | perform (site : Nat) (key : String) (args : List Val) (next : Val → Pending b) : Pending b
  | scope (site : Nat) (handler : Pending true) (next : Val → Pending b) : Pending b

def seq (t : Pending a) (k : Val → Pending b) (ordinary : a = false := by rfl) : Pending b :=
  match t with
  | .done v => k v
  | .resume .. => nomatch ordinary
  | .failed reason => .failed reason
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => seq (next r) k ordinary) site
  | .perform site key args next => .perform site key args (fun r => seq (next r) k ordinary)
  | .scope site child next => .scope site child (fun r => seq (next r) k ordinary)

/-- A deep handler is reinstalled on the rest of the body. The matching
clause itself runs outside this entire group. An outer handler can therefore
handle requests from both a nested clause and the continuation it resumes. -/
def discharge (m : Select) (c : Clauses (Pending true)) : Pending b → Pending b
  | .done v => .done v
  | .resume site v => .resume site v
  | .failed reason => .failed reason
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => discharge m c (next r)) site
  | .perform site key args next =>
    if m key then .scope site (c key args) (fun r => discharge m c (next r))
    else .perform site key args (fun r => discharge m c (next r))
  | .scope site child next =>
    .scope site (discharge m c child) (fun r => discharge m c (next r))

def interpret : Program b → Pending b
  | .done v => .done v
  | .resume site v => .resume site v
  | .failed reason => .failed reason
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => interpret (next r)) site
  | .perform site key args next => .perform site key args (fun r => interpret (next r))
  | .handle m c body next =>
    seq (discharge m (fun key args => interpret (c key args)) (interpret body))
      (fun r => interpret (next r))

structure Frame where
  selects : Select
  clause : Clauses (Behavior true)

abbrev Stack := List Frame

/-- First match from the top. Each installed clause closes over precisely
the stack below its frame, excluding itself and any later installations. -/
def findClause (key : String) (args : List Val) : Stack → Option (Behavior true)
  | [] => none
  | f :: rest => if f.selects key then some (f.clause key args) else findClause key args rest

def missing (key : String) : Behavior b := .failed ("unhandled operation " ++ key)

/-- Give an open source computation an enclosing environment. -/
def resolve (s : Stack) : Pending b → Behavior b
  | .done v => .done v
  | .resume site v => .transfer site v
  | .failed reason => .failed reason
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => resolve s (next r)) site
  | .perform site key args next =>
    match findClause key args s with
    | none => missing key
    | some h => .scope site h (fun r => resolve s (next r))
  | .scope site child next => .scope site (resolve s child) (fun r => resolve s (next r))

/-- Lower a perform to a fresh continuation returning its argument. The
caller consumes that value and proceeds in its original dynamic environment.
Popping a handler before running its clause only changes the environment
inside that clause. -/
def execute (s : Stack) : Program b → Behavior b
  | .done v => .done v
  | .resume site v => .transfer site v
  | .failed reason => .failed reason
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => execute s (next r)) site
  | .perform site key args next =>
    match findClause key args s with
    | none => missing key
    | some h => thenDo (.scope site h .done) (fun r => execute s (next r))
  | .handle m c body next =>
    let frame : Frame := ⟨m, fun key args => execute s (c key args)⟩
    thenDo (execute (frame :: s) body) (fun r => execute s (next r))

theorem resolve_seq (s : Stack) (t : Pending a) (k : Val → Pending b) (h : a = false) :
    resolve s (seq t k h) = thenDo (resolve s t) (fun v => resolve s (k v)) h := by
  induction t with
  | done | failed | cutoff => rfl
  | resume => contradiction
  | ask q next site ih => simp [seq, resolve, thenDo, ih]
  | scope site child next _ ih => simp [seq, resolve, thenDo, ih]
  | perform site key args next ih =>
    cases hfind : findClause key args s <;> simp [seq, resolve, thenDo, hfind, missing, ih]

theorem resolve_discharge (s : Stack) (m : Select) (c : Clauses (Pending true)) (t : Pending b) :
    resolve s (discharge m c t) =
      resolve (⟨m, fun key args => resolve s (c key args)⟩ :: s) t := by
  induction t with
  | done | resume | failed | cutoff => rfl
  | ask q next site ih => simp [discharge, resolve, ih]
  | scope site child next ih₁ ih₂ => simp [discharge, resolve, ih₁, ih₂]
  | perform site key args next ih =>
    cases h : m key <;> simp [discharge, resolve, findClause, h, ih]

/-- Equality of interaction trees holds before a host or input is chosen. -/
theorem lowering_correct (s : Stack) (p : Program b) :
    execute s p = resolve s (interpret p) := by
  induction p generalizing s with
  | done | resume | failed | cutoff => rfl
  | ask q next site ih => simp [interpret, execute, resolve, ih]
  | perform site key args next ih =>
    cases h : findClause key args s <;> simp [interpret, execute, resolve, h, thenDo, ih]
  | handle m c body next ih₁ ih₂ ih₃ =>
    simp [interpret, execute, resolve_seq, resolve_discharge, ih₁, ih₂, ih₃]

/-- Host requests and custom operations have distinct namespaces. -/
inductive Label where
  | host (effect : Effect)
  | operation (key : String)
  deriving DecidableEq, Repr

abbrev Row := List Label

/-- Each handled label contributes the unmasked effects of that clause.
A clause may use the same operation again, leaving it for an outer handler.
Unrelated labels, including all host effects, are preserved. -/
def residual (m : Select) (body : Row) (effects : String → Row) : Row :=
  body.flatMap fun
    | .host op => [.host op]
    | .operation key => if m key then effects key else [.operation key]

/-- A static may-row judgment after argument values and callback rows have
been instantiated. Branches and continuations must satisfy their bound for
every reply. The enclosing expression may weaken the residual bound. -/
def Admits (row : Row) : Program b → Prop
  | .done _ | .resume .. | .failed _ | .cutoff => True
  | .ask q next _ => .host q.effect ∈ row ∧ ∀ x, Admits row (next x)
  | .perform _ key _ next => .operation key ∈ row ∧ ∀ x, Admits row (next x)
  | .handle m c body next =>
      ∃ (inner : Row) (effects : String → Row),
        Admits inner body ∧
        (∀ key args, .operation key ∈ inner → m key = true → Admits (effects key) (c key args)) ∧
        residual m inner effects ⊆ row ∧
        ∀ x, Admits row (next x)

/-- Bound on requests still visible after applying scopes. -/
def Visible (row : Row) : Pending b → Prop
  | .done _ | .resume .. | .failed _ | .cutoff => True
  | .ask q next _ => .host q.effect ∈ row ∧ ∀ x, Visible row (next x)
  | .perform _ key _ next => .operation key ∈ row ∧ ∀ x, Visible row (next x)
  | .scope _ child next => Visible row child ∧ ∀ x, Visible row (next x)

theorem Visible.weaken {small big : Row} {p : Pending b} (valid : Visible small p)
    (sub : small ⊆ big) : Visible big p := by
  induction p with
  | done | resume | failed | cutoff => trivial
  | ask q next site ih | perform site q _ next ih =>
    exact ⟨sub valid.1, fun x => ih x (valid.2 x)⟩
  | scope site child next ih₁ ih₂ =>
    exact ⟨ih₁ valid.1, fun x => ih₂ x (valid.2 x)⟩

theorem visible_seq {row : Row} (p : Pending a) (k : Val → Pending b)
    (ordinary : a = false) (left : Visible row p) (right : ∀ x, Visible row (k x)) :
    Visible row (seq p k ordinary) := by
  induction p with
  | done v => exact right v
  | resume => contradiction
  | failed | cutoff => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih | scope _ _ _ _ ih =>
    exact ⟨left.1, fun x => ih x ordinary (left.2 x)⟩

theorem visible_discharge {row : Row} {effects : String → Row} (m : Select)
    (c : Clauses (Pending true)) (p : Pending b)
    (body : Visible row p)
    (clauses : ∀ key args, .operation key ∈ row → m key = true → Visible (effects key) (c key args)) :
    Visible (residual m row effects) (discharge m c p) := by
  induction p with
  | done | resume | failed | cutoff => trivial
  | ask q next site ih =>
    exact ⟨List.mem_flatMap.mpr ⟨.host q.effect, body.1, by simp⟩,
      fun x => ih x (body.2 x)⟩
  | scope site child next ih₁ ih₂ =>
    exact ⟨ih₁ body.1, fun x => ih₂ x (body.2 x)⟩
  | perform site key args next ih =>
    rw [discharge]
    split
    case isTrue hit =>
      refine ⟨Visible.weaken (clauses key args body.1 hit) ?_, fun x => ih x (body.2 x)⟩
      intro label member
      exact List.mem_flatMap.mpr ⟨.operation key, body.1, by simpa [hit] using member⟩
    case isFalse miss =>
      exact ⟨List.mem_flatMap.mpr ⟨.operation key, body.1, by simp [miss]⟩,
        fun x => ih x (body.2 x)⟩

theorem row_sound (p : Program b) (row : Row) (ok : Admits row p) :
    Visible row (interpret p) := by
  induction p generalizing row with
  | done | resume | failed | cutoff => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih => exact ⟨ok.1, fun x => ih x row (ok.2 x)⟩
  | handle m c body next ih₁ ih₂ ih₃ =>
    obtain ⟨inner, effects, bodyOk, clausesOk, sub, nextOk⟩ := ok
    apply visible_seq _ _ rfl _ (fun x => ih₃ x row (nextOk x))
    apply Visible.weaken _ sub
    exact visible_discharge m _ _ (ih₂ inner bodyOk)
      (fun key args mem hit => ih₁ key args _ (clausesOk key args mem hit))

def Closed (row : Row) : Prop := ∀ key, Label.operation key ∉ row

def Resolved : Pending b → Prop
  | .done _ | .resume .. | .failed _ | .cutoff => True
  | .perform .. => False
  | .ask _ next _ => ∀ x, Resolved (next x)
  | .scope _ child next => Resolved child ∧ ∀ x, Resolved (next x)

theorem Visible.resolved {row : Row} {p : Pending b} (valid : Visible row p)
    (closed : Closed row) : Resolved p := by
  induction p with
  | done | resume | failed | cutoff => trivial
  | perform _ key _ _ _ => exact closed key valid.1
  | ask _ _ _ ih => exact fun x => ih x (valid.2 x)
  | scope _ _ _ ih₁ ih₂ => exact ⟨ih₁ valid.1, fun x => ih₂ x (valid.2 x)⟩

/-- If the entry row has no user operations, no reply path can ask the
host for one, even from a clause that re-performs its own operation. -/
theorem no_escape (p : Program b) (row : Row) (ok : Admits row p) (closed : Closed row) :
    Resolved (interpret p) :=
  (row_sound p row ok).resolved closed

def Permitted (row : Row) : Event → Prop
  | .host q _ _ => .host q.effect ∈ row
  | .create .. | .resume .. => True

/-- Actual request events, including a final failed host request, stay within
the static bound. The control observer is allowed to affect later replies. -/
theorem observe_bound (host : Handler σ) (row : Row) (t : Pending b)
    (slot : Slot b) (n : Nat) (s : σ) (control : ControlObserver σ) (ok : Visible row t) :
    ∀ e ∈ (observe host (resolve [] t) slot n s control).events, Permitted row e := by
  induction t generalizing n s with
  | done | resume | failed | cutoff | perform =>
    simp [resolve, findClause, missing, observe, Permitted]
  | ask q next site ih =>
    cases h : host q s with
    | mk reply state =>
      cases reply with
      | error e => simpa [resolve, observe, h, Permitted] using ok.1
      | ok x =>
        simp [resolve, observe, h, Report.prepend, Permitted]
        exact ⟨ok.1, ih x slot n state (ok.2 x)⟩
  | scope site child next ih₁ ih₂ =>
    have bound := ih₁ n (n+1) (control (.create n) s) ok.1
    rw [resolve, observe]
    split
    case isFalse => simp
    generalize he : observe host (resolve [] child) n (n+1) (control (.create n) s) control = mid at *
    cases h : mid.result with
    | none => simpa [h, Report.prepend, Permitted] using bound
    | some out =>
      cases out with
      | error e => simpa [h, Report.prepend, Permitted] using bound
      | ok x =>
        simp [h, Report.prepend, Permitted]
        intro e member
        exact member.elim (bound e) (ih₂ x slot mid.nextId mid.state (ok.2 x) e)

/-- Both models issue the same requests in the same order, with the same
control events, result and final state for every common initial state. -/
theorem agreement (p : Program false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ := passive) :
    report host (execute [] p) s control = report host (resolve [] (interpret p)) s control := by
  rw [lowering_correct]

/-- A checked entry with a closed row has no unhandled operation. Its target
report agrees with its source report, respects the host row and obeys the
linear use bound for each fresh ID. -/
theorem handled_execution (p : Program false) (row : Row) (ok : Admits row p)
    (closed : Closed row) (host : Handler σ) (s : σ) (control : ControlObserver σ := passive) :
    let r := report host (execute [] p) s control
    Resolved (interpret p) ∧
    r = report host (resolve [] (interpret p)) s control ∧
    (∀ e ∈ r.events, Permitted row e) ∧ (∀ id, Usage id r) := by
  rw [lowering_correct]
  exact ⟨no_escape p row ok closed, rfl,
    observe_bound host row (interpret p) () 0 s control (row_sound p row ok),
    fun id => closed_usage host _ s id control⟩

theorem prefix_linearity (p : Program false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ) (events : List Event)
    (seen : events.IsPrefix (report host (execute [] p) s control).events) (id : Nat) :
    resumes id events ≤ 1 :=
  at_most_once (run := fun _ => execute [] p) (host := host) (s := s)
    (control := control) (trace := events) ⟨0, seen⟩ id

theorem normal_linearity (p : Program false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ) (id : Nat) :
    let r := report host (execute [] p) s control
    ∀ v, r.result = some (.ok v) → 0 < creates id r.events →
      creates id r.events = 1 ∧ resumes id r.events = 1 := by
  intro r v success created
  exact exactly_once (run := fun _ => execute [] p) (host := host) (s := s)
    (control := control) (r := r) ⟨0, v, rfl, success⟩ id created

/-- The standard virtual host supplies the same input, files, signal schedule
and fault ticks. Report equality includes partial writes and pending signals. -/
theorem same_world (p : Program false) (w : HostEffects.World) :
    report HostEffects.handle (execute [] p) w =
      report HostEffects.handle (resolve [] (interpret p)) w :=
  agreement p _ w

namespace Polymorphic

/-- Variables name both the callback's argument position and the stage of
invocation. A mask affects only this use of this stage. -/
abbrev Variable := Nat × Nat
abbrev Actuals := Variable → Row

inductive Term where
  | fixed (labels : Row)
  | callback (pos : Variable) (hidden : Select)

abbrev Scheme := List Term

def keep (m : Select) : Label → Bool
  | .host _ => true
  | .operation key => !m key

def termRow (env : Actuals) : Term → Row
  | .fixed labels => labels
  | .callback pos hidden => (env pos).filter (keep hidden)

def instantiate (env : Actuals) (s : Scheme) : Row := s.flatMap (termRow env)

def without (m : Select) : Term → Term
  | .fixed labels => .fixed (labels.filter (keep m))
  | .callback pos hidden => .callback pos (fun key => m key || hidden key)

theorem mask_substitution (env : Actuals) (s : Scheme) (m : Select) :
    instantiate env (s.map (without m)) = (instantiate env s).filter (keep m) := by
  rw [instantiate, instantiate, List.flatMap_map, List.filter_flatMap]
  congr 1
  funext t
  cases t with
  | fixed => rfl
  | callback pos hidden =>
    simp only [termRow, without, List.filter_filter]
    congr 1
    funext label
    cases label <;> simp [keep]

/-- When a variable occurs on two paths, normalizing those uses to one
variable must retain only the exclusions common to both paths. -/
theorem merge_masks (env : Actuals) (v : Variable) (left right : Select) (label : Label) :
    label ∈ termRow env (.callback v (fun key => left key && right key)) ↔
      label ∈ termRow env (.callback v left) ∨ label ∈ termRow env (.callback v right) := by
  cases label with
  | host => simp [termRow, keep]
  | operation key =>
    cases l : left key <;> cases r : right key <;> simp [termRow, keep, l, r]

def canRequest (s : Scheme) (key : String) : Bool :=
  s.any fun
    | .fixed labels => decide (Label.operation key ∈ labels)
    | .callback _ hidden => !hidden key

theorem request_bound {env : Actuals} {s : Scheme} {key : String}
    (mem : Label.operation key ∈ instantiate env s) : canRequest s key = true := by
  obtain ⟨t, here, op⟩ := List.mem_flatMap.mp mem
  refine List.any_eq_true.mpr ⟨t, here, ?_⟩
  cases t with
  | fixed => exact decide_eq_true op
  | callback => exact (List.mem_filter.mp op).2

/-- An unknown callback may need any clause it does not already mask.
Clause rows are included outside the mask, even on same-key forwarding. -/
def handled (keys : List String) (body : Scheme) (clauses : String → Scheme) : Scheme :=
  body.map (without keys.contains) ++ (keys.filter (canRequest body)).flatMap clauses

theorem substitution_bound (env : Actuals) (keys : List String) (body : Scheme)
    (clauses : String → Scheme) :
    residual keys.contains (instantiate env body) (fun key => instantiate env (clauses key)) ⊆
      instantiate env (handled keys body clauses) := by
  intro label mem
  obtain ⟨source, here, result⟩ := List.mem_flatMap.mp mem
  unfold handled
  rw [show ∀ l r, instantiate env (l ++ r) = instantiate env l ++ instantiate env r from
    fun _ _ => List.flatMap_append, mask_substitution, List.mem_append]
  cases source with
  | host op =>
    simp at result
    exact .inl (List.mem_filter.mpr ⟨result.symm ▸ here, by simp [result, keep]⟩)
  | operation key =>
    by_cases hit : key ∈ keys
    · right
      rw [instantiate, List.flatMap_assoc]
      exact List.mem_flatMap.mpr ⟨key, List.mem_filter.mpr
        ⟨hit, request_bound here⟩, by simpa [hit, instantiate] using result⟩
    · simp [hit] at result
      exact .inl (List.mem_filter.mpr ⟨result.symm ▸ here, by simp [result, keep, hit]⟩)

theorem handle_admits (env : Actuals) (keys : List String) (body : Program false)
    (c : Clauses (Program true)) (inner : Scheme) (effects : String → Scheme)
    (bodyOK : Admits (instantiate env inner) body)
    (clausesOK : ∀ key args, canRequest inner key = true → key ∈ keys →
      Admits (instantiate env (effects key)) (c key args)) :
    Admits (instantiate env (handled keys inner effects)) (.handle keys.contains c body .done) :=
  ⟨_, _, bodyOK, fun key args mem hit =>
    clausesOK key args (request_bound mem) (List.contains_iff_mem.mp hit),
    substitution_bound env keys inner effects, fun _ => trivial⟩

end Polymorphic

namespace Examples

private def message : List Val → String
  | [.str text] => text
  | _ => ""

def console (text : String) : Program false :=
  .handle (· == "Log.log")
    (fun _ args => .ask (.print (message args)) (fun _ => .resume 2 .unit))
    (.perform 1 "Log.log" [.str text] .done) .done

theorem console_checked (text : String) :
    Admits [.host .print] (console text) ∧ Closed [.host .print] := by
  refine ⟨⟨[.operation "Log.log"], fun _ => [.host .print], ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [Admits, Request.effect, residual, Closed]

theorem console_success (text : String) :
    let r := report HostEffects.handle (execute [] (console text)) {}
    r.state.stdout = HostEffects.lineBytes text ∧
    r.events = [.create 0 1, .host (.print text) none (.ok ()), .resume 0 2 .unit] ∧
    r.result = some (.ok .unit) := by
  cbv
  simp [message]

/-- A failed print may commit a byte prefix, but never reaches resume. -/
theorem console_failed (text reason : String) (count : Nat) :
    let start : HostEffects.World := {schedule := [{fault := some (.writePrefix count reason)}]}
    let r := report HostEffects.handle (execute [] (console text)) start
    r.state.stdout = (HostEffects.lineBytes text).take count ∧
    r.events = [.create 0 1, .host (.print text) none (.error reason)] ∧
    r.result = some (.error reason) := by
  simp [console, execute, findClause, thenDo, message, report]
  erw [observe, if_pos (by decide : 0 < UInt64.size - 1)]
  exact ⟨rfl, rfl, rfl⟩

/-- The sibling operation in the same group is unavailable inside the first
clause. It becomes available again when control returns to the body. -/
def nested : Program false :=
  .handle (· == "Env.get") (fun _ _ => .resume 1 (.str "outer"))
    (.handle (fun key => key == "Env.read" || key == "Env.get")
      (fun key _ => if key == "Env.read" then
        .perform 2 "Env.get" [] (fun x => .resume 3 x)
        else .resume 4 (.str "inner"))
      (.perform 5 "Env.read" [] (fun x =>
        .perform 6 "Env.get" [] (fun y => .done (.pair x y)))) .done) .done

theorem group_scope :
    let r := report HostEffects.handle (execute [] nested) {}
    r.result = some (.ok (.pair (.str "outer") (.str "inner"))) ∧
    r.events = [.create 0 5, .create 1 2, .resume 1 1 (.str "outer"),
      .resume 0 3 (.str "outer"), .create 2 6, .resume 2 4 (.str "inner")] := by
  cbv

end Examples

#print axioms lowering_correct
#print axioms row_sound
#print axioms handled_execution
#print axioms prefix_linearity
#print axioms normal_linearity
#print axioms same_world
#print axioms Polymorphic.handle_admits
#print axioms Polymorphic.merge_masks
#print axioms Examples.console_checked
#print axioms Examples.console_success
#print axioms Examples.console_failed
#print axioms Examples.group_scope

end Risp.EffectHandlers
