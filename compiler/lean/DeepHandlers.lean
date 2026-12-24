import EffectHandlers

/-!
A non-tail resumption runs the rest of the handled expression, obtains its
answer, and only then executes the part of the clause following the resume.
The answer type may differ from the type of the operation's reply.

This semantics starts after expression evaluation has exposed the operands of
each request. It reuses IOCompiler.Val (including function items and closures).
A clause is split at its unique transfer into a prefix and a postprocessor.
The prefix passes any captured locals or branch tags to the postprocessor
in 'saved'. The token itself cannot be saved. Recursion may be observed to
any finite unfolding using 'cutoff'.
-/
namespace Risp.DeepHandlers
open IOCompiler IOEffects
open ContLinear (Event Report ControlObserver passive creates resumes hit Usage)
open EffectHandlers (Select Label Row Closed residual Permitted)

structure Answer where
  value : Val
  saved : Val := .unit

/-- An ordinary computation can finish with a value. A clause prefix with
a live token can finish only by consuming it. Code after resume is ordinary
code and may include new handler scopes and new operations. -/
inductive Code : Bool → Type where
  | done (v : Val) : Code false
  | resume (site : Nat) (reply : Val) (saved : Val := .unit) : Code true
  | failed (e : String) : Code b
  | cutoff : Code b
  | ask (q : Request) (next : Reply q → Code b) (site : Option Nat := none) : Code b
  | perform (site : Nat) (key : String) (args : List Val) (next : Val → Code b) : Code b
  | handle (selects : Select)
      (pre : String → List Val → Code true)
      (post : String → List Val → Answer → Val → Code false)
      (body : Code false) (next : Val → Code b) : Code b

/-- The indices of 'Flow out n' give the number of live tokens on normal
exit and at entry. This tracks tokens awaiting a transfer, independently of
the list of postprocessors whose tokens have already been consumed. -/
inductive Flow (out : Nat) : Nat → Type where
  | done (x : Answer) : Flow out out
  | failed (e : String) : Flow out n
  | cutoff : Flow out n
  | ask (q : Request) (next : Reply q → Flow out n) (site : Option Nat) : Flow out n
  | request (site : Nat) (key : String) (args : List Val) (next : Val → Flow out n) : Flow out n
  | create (site : Nat) (next : Flow out (n+1)) : Flow out n
  | transfer (site : Nat) (reply : Val) (next : Flow out n) : Flow out (n+1)

def bind (t : Flow m n) (k : Answer → Flow d m) : Flow d n :=
  match t with
  | .done x => k x
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun a => bind (next a) k) site
  | .request site key args next => .request site key args (fun a => bind (next a) k)
  | .create i rest => .create i (bind rest k)
  | .transfer i v rest => .transfer i v (bind rest k)

theorem bind_done (t : Flow m n) : bind t .done = t := by
  induction t with
  | done | failed | cutoff => rfl
  | ask _ _ _ ih | request _ _ _ _ ih | create _ _ ih | transfer _ _ _ ih =>
    simp [bind, ih]

theorem bind_bind (t : Flow m n) (f : Answer → Flow d m) (g : Answer → Flow a d) :
    bind (bind t f) g = bind t (fun x => bind (f x) g) := by
  induction t with
  | done | failed | cutoff => rfl
  | ask _ _ _ ih | request _ _ _ _ ih | create _ _ ih | transfer _ _ _ ih =>
    simp [bind, ih]

abbrev Post (n : Nat) := Answer → Flow n n

structure Frame (n : Nat) where
  selects : Select
  pre : String → List Val → (i : Nat) → Flow i (i+1)
  post : String → List Val → Answer → Post n

/-- The source gives a clause the deep continuation, delimited by this
handle. Forwarded requests retain that continuation. Both parts of the
clause run outside this frame. -/
def discharge (f : Frame d) (t : Flow d n) : Flow d n :=
  match t with
  | .done a => .done a
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun x => discharge f (next x)) site
  | .create i rest => .create i (discharge f rest)
  | .transfer i v rest => .transfer i v (discharge f rest)
  | .request site key args next =>
    if f.selects key then
      .create site (bind (f.pre key args n) fun r =>
        bind (discharge f (next r.value)) (f.post key args r))
    else .request site key args (fun x => discharge f (next x))

/-- A handler frame's postprocessing stack is drained on success. Failure
and cutoff short-circuit the rest of the stack through 'bind'. -/
def drain (x : Answer) : List (Post d) → Flow d d
  | [] => .done x
  | post :: rest => bind (post x) (fun y => drain y rest)

/-- The target registers a postprocessor when the clause returns its reply.
The rest of the expression runs with this frame still installed, and the
newest postprocessor runs first. Passing an unhandled request to an outer
frame suspends the current frame with its accumulated stack intact. -/
def route (f : Frame d) (t : Flow d n) (pending : List (Post d)) : Flow d n :=
  match t with
  | .done a => drain a pending
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun x => route f (next x) pending) site
  | .create i rest => .create i (route f rest pending)
  | .transfer i v rest => .transfer i v (route f rest pending)
  | .request site key args next =>
    if f.selects key then
      .create site (bind (f.pre key args n) fun r =>
        route f (next r.value) (f.post key args r :: pending))
    else .request site key args (fun x => route f (next x) pending)

theorem route_correct (f : Frame d) (t : Flow d n) (pending : List (Post d)) :
    route f t pending = bind (discharge f t) (fun x => drain x pending) := by
  induction t generalizing pending with
  | done | failed | cutoff => rfl
  | ask _ _ _ ih | create _ _ ih | transfer _ _ _ ih =>
    simp [route, discharge, bind, ih]
  | request site key args next ih =>
    cases h : f.selects key <;> simp [route, discharge, bind, bind_bind, drain, h, ih]

theorem frame_correct (f : Frame d) (t : Flow d n) :
    route f t [] = discharge f t := by
  rw [route_correct]
  exact bind_done _

def interpret (n : Nat) : Code b → Flow n (n + b.toNat)
  | .done v => .done {value := v}
  | .resume i v saved => .transfer i v (.done ⟨v,saved⟩)
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => interpret n (next r)) site
  | .perform site key args next =>
    .request site key args (fun r => interpret n (next r))
  | .handle selects pre post body next =>
    let d := n + b.toNat
    let frame : Frame d :=
      ⟨selects, fun key args i => interpret i (pre key args),
        fun key args r x => interpret d (post key args r x.value)⟩
    bind (discharge frame (interpret d body)) (fun x => interpret n (next x.value))

def execute (n : Nat) : Code b → Flow n (n + b.toNat)
  | .done v => .done {value := v}
  | .resume i v saved => .transfer i v (.done ⟨v,saved⟩)
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => execute n (next r)) site
  | .perform site key args next =>
    .request site key args (fun r => execute n (next r))
  | .handle selects pre post body next =>
    let d := n + b.toNat
    let frame : Frame d :=
      ⟨selects, fun key args i => execute i (pre key args),
        fun key args r x => execute d (post key args r x.value)⟩
    bind (route frame (execute d body) []) (fun x => execute n (next x.value))

theorem lowering_correct (c : Code b) (n : Nat) : execute n c = interpret n c := by
  induction c generalizing n with
  | done | resume | failed | cutoff => rfl
  | ask _ _ _ ih | perform _ _ _ _ ih => simp [execute, interpret, ih]
  | handle _ _ _ _ _ p q b k => simp [execute, interpret, frame_correct, p, q, b, k]

/-- A single syntactic resume under a chain of bindings. Each binding
updates the live environment (a value, possibly a tuple of captures).
The suffix sees the environment at the transfer and the resumed answer. -/
inductive Clause where
  | resume (site : Nat) (reply : Val → Val) (suffix : Val → Val → Code false)
  | ask (q : Val → Request) (update : (env : Val) → Reply (q env) → Val)
      (rest : Clause) (site : Option Nat := none)
  | perform (site : Nat) (key : String) (args : Val → List Val)
      (update : Val → Val → Val) (rest : Clause)

namespace Clause

/-- Direct evaluation keeps the local bindings in lexical scope across
the continuation call. An unsuccessful call never reaches the suffix. -/
def direct (k : Val → Flow d n) (c : Clause) (env : Val) : Flow d (n+1) :=
  match c with
  | .resume site reply suffix =>
    .transfer site (reply env)
      (bind (k (reply env)) (fun x => interpret d (suffix env x.value)))
  | .ask q update rest site =>
    .ask (q env) (fun x => direct k rest (update env x)) site
  | .perform site key args update rest =>
    .request site key (args env) (fun x => direct k rest (update env x))

/-- Extract the prefix and save its final environment alongside the reply. -/
def before (c : Clause) (env : Val) : Code true :=
  match c with
  | .resume site reply _ => .resume site (reply env) env
  | .ask q update rest site => .ask (q env) (fun x => before rest (update env x)) site
  | .perform site key args update rest =>
    .perform site key (args env) (fun x => before rest (update env x))

def after : Clause → Answer → Val → Code false
  | .resume _ _ suffix => fun r => suffix r.saved
  | .ask _ _ rest _ | .perform _ _ _ _ rest => after rest

/-- Interaction-tree equality for any continuation, before the host or
dynamic token identifiers are chosen. The prefix uses the target executor. -/
theorem split_correct (k : Val → Flow d n) (c : Clause) (env : Val) :
    bind (execute n (c.before env)) (fun r =>
      bind (k r.value) (fun x => execute d (c.after r x.value))) = c.direct k env := by
  induction c generalizing env with
  | resume => simp [before, after, interpret, direct, bind, lowering_correct]
  | ask _ _ _ _ ih | perform _ _ _ _ _ ih =>
    simp [before, after, execute, direct, bind]
    exact funext fun x => ih _

/-- Install a split clause. The initial environment contains the captured
values and arguments in the order chosen by the caller. -/
def install (c : Clause) (key : String) (init : List Val → Val) : Frame d :=
  ⟨(· == key), fun _ args i => execute i (c.before (init args)),
    fun _ _ r x => execute d (c.after r x.value)⟩

/-- The frame's actual LIFO scheduler implements a direct call in which
the deep continuation re-enters that same frame. -/
theorem run_match (c : Clause) (key : String) (init : List Val → Val)
    (site : Nat) (args : List Val) (next : Val → Flow d n) :
    let f := c.install (d := d) key init
    route f (.request site key args next) [] =
      .create site (c.direct (fun v => route f (next v) []) (init args)) := by
  intro f
  simp only [frame_correct]
  rw [discharge, if_pos (show f.selects key = true by simp [f, install])]
  exact congrArg (Flow.create site)
    (c.split_correct (fun v => discharge f (next v)) (init args))

end Clause

/-- The frame stack also stores the continuation *after* each handle.
A nested scope can have a different live-token count from its caller. -/
inductive Stack (out : Nat) : Nat → Type where
  | nil : Stack out out
  | push (f : Frame d) (pending : List (Post d))
      (after : Answer → Flow m d) (outer : Stack out m) : Stack out d

/-- Supply the outer scopes of an open computation. -/
def run (s : Stack out d) (t : Flow d n) : Flow out n :=
  match s with
  | .nil => t
  | .push f pending after outer => run outer (bind (route f t pending) after)

/-- Search from the top, suspending each missed frame with its original
postprocessing stack. At the first hit, the prefix is exposed only to the
outer scopes. Returning its reply re-enters the suspended computation
with a new postprocessor on the matching frame. -/
def dispatch (s : Stack out d) (site : Nat) (key : String) (args : List Val)
    (next : Val → Flow d n) : Flow out n :=
  match s with
  | .nil => .request site key args next
  | .push f pending after outer =>
    if f.selects key then
      .create site (run outer (bind (f.pre key args n) fun r =>
        bind (route f (next r.value) (f.post key args r :: pending)) after))
    else
      dispatch outer site key args (fun v => bind (route f (next v) pending) after)

theorem run_create (s : Stack out d) (site : Nat) (t : Flow d (n+1)) :
    run s (.create site t) = .create site (run s t) := by
  induction s with
  | nil => rfl
  | push _ _ _ _ ih => simp [run, route, bind, ih]

/-- Frame-by-frame lowering and nearest-handler search agree even for
nonempty stacks of delayed work on intervening frames. -/
theorem run_request (s : Stack out d) (site : Nat) (key : String) (args : List Val)
    (next : Val → Flow d n) :
    run s (.request site key args next) = dispatch s site key args next := by
  induction s with
  | nil => rfl
  | push f pending after outer ih =>
    cases h : f.selects key <;> simp [run, route, bind, dispatch, h, run_create, bind_bind, ih]

theorem enter_handle (s : Stack out n) (m : Select)
    (pre : String → List Val → Code true) (post : String → List Val → Answer → Val → Code false)
    (body : Code false) (next : Val → Code b) :
    let d := n + b.toNat
    let frame : Frame d :=
      ⟨m, fun key args i => execute i (pre key args),
        fun key args r x => execute d (post key args r x.value)⟩
    run s (interpret n (.handle m pre post body next)) =
      run (.push frame [] (fun x => execute n (next x.value)) s) (execute d body) := by
  rw [← lowering_correct]
  rfl

theorem dispatch_correct (s : Stack out n) (site : Nat) (key : String) (args : List Val)
    (next : Val → Code b) :
    run s (interpret n (.perform site key args next)) =
      dispatch s site key args (fun v => execute n (next v)) := by
  rw [← lowering_correct, execute, run_request]

/-- Both parts of a clause contribute to its unmasked row. In particular,
effects in a postprocessor cannot be hidden by this same handler. -/
def Admits (row : Row) : Code b → Prop
  | .done _ | .resume .. | .failed _ | .cutoff => True
  | .ask q next _ => .host q.effect ∈ row ∧ ∀ x, Admits row (next x)
  | .perform _ key _ next => .operation key ∈ row ∧ ∀ x, Admits row (next x)
  | .handle m pre post body next =>
    ∃ (inner : Row) (effects : String → Row),
      Admits inner body ∧
      (∀ key args, .operation key ∈ inner → m key = true →
        Admits (effects key) (pre key args) ∧
        ∀ reply x, Admits (effects key) (post key args reply x)) ∧
      residual m inner effects ⊆ row ∧
      ∀ x, Admits row (next x)

def Visible (row : Row) : Flow d n → Prop
  | .done _ | .failed _ | .cutoff => True
  | .ask q next _ => .host q.effect ∈ row ∧ ∀ x, Visible row (next x)
  | .request _ key _ next => .operation key ∈ row ∧ ∀ x, Visible row (next x)
  | .create _ rest | .transfer _ _ rest => Visible row rest

theorem Visible.weaken {small big : Row} {t : Flow d n} (valid : Visible small t)
    (sub : small ⊆ big) : Visible big t := by
  induction t with
  | done | failed | cutoff => trivial
  | ask _ _ _ ih | request _ _ _ _ ih => exact ⟨sub valid.1, fun x => ih x (valid.2 x)⟩
  | create _ _ ih | transfer _ _ _ ih => exact ih valid

theorem visible_bind {row : Row} (t : Flow m n) (k : Answer → Flow d m)
    (left : Visible row t) (right : ∀ x, Visible row (k x)) : Visible row (bind t k) := by
  induction t with
  | done x => exact right x
  | failed | cutoff => trivial
  | ask _ _ _ ih | request _ _ _ _ ih => exact ⟨left.1, fun x => ih x (left.2 x)⟩
  | create _ _ ih | transfer _ _ _ ih => exact ih left

theorem visible_discharge {row : Row} {effects : String → Row} (f : Frame d) (t : Flow d n)
    (body : Visible row t)
    (clauses : ∀ key args, .operation key ∈ row → f.selects key = true →
      (∀ i, Visible (effects key) (f.pre key args i)) ∧
      ∀ r x, Visible (effects key) (f.post key args r x)) :
    Visible (residual f.selects row effects) (discharge f t) := by
  induction t with
  | done | failed | cutoff => trivial
  | ask q next site ih =>
    exact ⟨List.mem_flatMap.mpr ⟨.host q.effect, body.1, by simp⟩,
      fun x => ih x (body.2 x)⟩
  | create _ _ ih | transfer _ _ _ ih => exact ih body
  | request site key args next ih =>
    rw [discharge]
    split
    case isTrue selected =>
      obtain ⟨pre, post⟩ := clauses key args body.1 selected
      have sub : effects key ⊆ residual f.selects row effects := by
        intro label mem
        exact List.mem_flatMap.mpr ⟨.operation key, body.1, by simpa [selected] using mem⟩
      exact visible_bind _ _ ((pre _).weaken sub) fun r =>
        visible_bind _ _ (ih r.value (body.2 _)) fun x => (post r x).weaken sub
    case isFalse miss =>
      exact ⟨List.mem_flatMap.mpr ⟨.operation key, body.1, by simp [miss]⟩,
        fun x => ih x (body.2 x)⟩

theorem row_sound (p : Code b) (row : Row) (n : Nat) (ok : Admits row p) :
    Visible row (interpret n p) := by
  induction p generalizing row n with
  | done | resume | failed | cutoff => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih => exact ⟨ok.1, fun x => ih x row n (ok.2 x)⟩
  | handle m pre post body next p q h k =>
    obtain ⟨inner, effects, bodyOk, clausesOk, sub, nextOk⟩ := ok
    rw [interpret]
    apply visible_bind _ _ _ (fun x => k x.value row n (nextOk x.value))
    apply Visible.weaken _ sub
    refine visible_discharge (effects := effects) ⟨m, _, _⟩ _ (h inner _ bodyOk) ?_
    intro key args mem selected
    obtain ⟨preOk, postOk⟩ := clausesOk key args mem selected
    exact ⟨fun i => p key args _ i preOk, fun r x => q key args r x.value _ _ (postOk r x.value)⟩

def Resolved : Flow d n → Prop
  | .done _ | .failed _ | .cutoff => True
  | .request .. => False
  | .ask _ next _ => ∀ x, Resolved (next x)
  | .create _ rest | .transfer _ _ rest => Resolved rest

theorem Visible.resolved {row : Row} {t : Flow d n} (valid : Visible row t)
    (closed : Closed row) : Resolved t := by
  induction t with
  | done | failed | cutoff => trivial
  | request _ key _ _ _ => exact closed key valid.1
  | ask _ _ _ ih => exact fun x => ih x (valid.2 x)
  | create _ _ ih | transfer _ _ _ ih => exact ih valid

/-- The dynamic token stack contains the outstanding prefix obligations.
The stack of delayed postprocessors is separate and no longer owns any
such token. A host failure aborts execution, preserving the prior events. -/
def observe (host : Handler σ) (t : Flow 0 n) (stack : List Nat) (next : Nat) (s : σ)
    (control : ControlObserver σ) : Report σ :=
  match t with
  | .done x => ⟨[], some (.ok x.value), s, next⟩
  | .failed e => ⟨[], some (.error e), s, next⟩
  | .cutoff => ⟨[], none, s, next⟩
  | .request _ key .. => ⟨[], some (.error ("unhandled operation " ++ key)), s, next⟩
  | .ask q send site =>
    let (ans, s') := host q s
    match ans with
    | .ok x => .prepend [.host q site (.ok x)] (observe host (send x) stack next s' control)
    | .error msg => ⟨[.host q site (.error msg)], some (.error (locatedError q site msg)), s', next⟩
  | .create site rest =>
    if next < UInt64.size - 1 then
      .prepend [.create next site]
        (observe host rest (next :: stack) (next+1) (control (.create next) s) control)
    else ⟨[], some (.error "continuation identifier exhausted"), s, next⟩
  | .transfer site v rest =>
    match stack with
    | [] => ⟨[], some (.error "missing continuation"), s, next⟩
    | token :: tail =>
      .prepend [.resume token site v]
        (observe host rest tail next (control (.resume token) s) control)

theorem observe_bound (host : Handler σ) (row : Row) (t : Flow 0 n) (stack : List Nat)
    (next : Nat) (s : σ) (control : ControlObserver σ) (ok : Visible row t) :
    ∀ e ∈ (observe host t stack next s control).events, Permitted row e := by
  induction t generalizing stack next s with
  | done | failed | cutoff | request => simp [observe]
  | ask q send site ih =>
    cases h : host q s with
    | mk reply state =>
      cases reply with
      | error e => simpa [observe, h, Permitted] using ok.1
      | ok x =>
        simp [observe, h, Report.prepend, Permitted]
        exact ⟨ok.1, ih x stack next state (ok.2 x)⟩
  | create site rest ih =>
    rw [observe]
    split
    · simpa [Report.prepend, Permitted] using
        ih (next :: stack) (next+1) (control (.create next) s) ok
    · simp
  | transfer site reply rest ih =>
    cases stack with
    | nil => simp [observe]
    | cons token tail =>
      simpa [observe, Report.prepend, Permitted] using ih tail next (control (.resume token) s) ok

private def mark (id n : Nat) := if id < n then 1 else 0

private theorem mark_succ (id n : Nat) : mark id (n+1) = mark id n + hit id n := by
  unfold mark hit
  split <;> split <;> split <;> omega

private def credits (id : Nat) : List Nat → Nat
  | [] => 0
  | token :: tail => hit id token + credits id tail

/-- Every resumption pays for itself from the starting stack or an
allocation in the trace. Normal completion leaves no unused credit. -/
private theorem usage (host : Handler σ) (t : Flow 0 n) (stack : List Nat)
    (next : Nat) (s : σ) (control : ControlObserver σ) (id : Nat) (length : stack.length = n) :
    let r := observe host t stack next s control
    creates id r.events + mark id next = mark id r.nextId ∧
    resumes id r.events ≤ creates id r.events + credits id stack ∧
    (∀ x, r.result = some (.ok x) → resumes id r.events = creates id r.events + credits id stack) := by
  induction t generalizing stack next s with
  | done => cases stack <;> simp_all [observe, creates, resumes, credits]
  | failed | cutoff | request => simp [observe, creates, resumes]
  | ask q send site ih =>
    cases h : host q s with
    | mk reply state =>
      cases reply with
      | error e => simp [observe, h, creates, resumes]
      | ok x => simpa [observe, h, Report.prepend, creates, resumes] using ih x stack next state length
  | create site rest ih =>
    dsimp only
    rw [observe]
    split
    case isFalse => simp [creates, resumes]
    obtain ⟨made, used, normal⟩ :=
      ih (next :: stack) (next+1) (control (.create next) s) (by simp [length])
    have step := mark_succ id next
    simp only [Report.prepend, List.cons_append, List.nil_append, creates, resumes, credits] at *
    refine ⟨by omega, by omega, fun x h => ?_⟩
    specialize normal x h
    omega
  | transfer site reply rest ih =>
    cases stack with
    | nil => simp at length
    | cons token tail =>
      obtain ⟨made, used, normal⟩ :=
        ih tail next (control (.resume token) s) (by simpa using length)
      simp only [observe, Report.prepend, List.cons_append, List.nil_append, creates, resumes, credits]
      refine ⟨made, by omega, fun x h => ?_⟩
      specialize normal x h
      omega

def report (host : Handler σ) (t : Flow 0 0) (s : σ)
    (control : ControlObserver σ := passive) : Report σ :=
  observe host t [] 0 s control

theorem closed_usage (host : Handler σ) (t : Flow 0 0) (s : σ) (id : Nat)
    (control : ControlObserver σ := passive) : Usage id (report host t s control) := by
  obtain ⟨made, used, normal⟩ := usage host t [] 0 s control id rfl
  simp only [mark, Nat.not_lt_zero, if_false, Nat.add_zero, credits] at made used normal
  refine ⟨?_, used, normal⟩
  dsimp only [report]
  rw [made]
  split <;> decide

/-- Agreement includes output, file effects, input consumption, signals,
host failures, control events and the dynamic identifiers passed to hooks. -/
theorem agreement (p : Code false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ := passive) :
    report host (execute 0 p) s control = report host (interpret 0 p) s control := by
  rw [lowering_correct]

theorem same_world (p : Code false) (w : HostEffects.World) :
    report HostEffects.handle (execute 0 p) w =
      report HostEffects.handle (interpret 0 p) w :=
  agreement p _ w

theorem handled_execution (p : Code false) (row : Row) (ok : Admits row p)
    (closed : Closed row) (host : Handler σ) (s : σ) (control : ControlObserver σ := passive) :
    let r := report host (execute 0 p) s control
    Resolved (execute 0 p) ∧ Resolved (interpret 0 p) ∧
    r = report host (interpret 0 p) s control ∧
    (∀ e ∈ r.events, Permitted row e) ∧ (∀ id, Usage id r) := by
  rw [lowering_correct]
  have bound := row_sound p row 0 ok
  exact ⟨bound.resolved closed, bound.resolved closed, rfl,
    observe_bound host row _ [] 0 s control bound, fun id => closed_usage host _ s id control⟩

theorem prefix_linearity (p : Code false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ) (events : List Event)
    (seen : events.IsPrefix (report host (execute 0 p) s control).events) (id : Nat) :
    resumes id events ≤ 1 := by
  obtain ⟨bound, used, _⟩ := closed_usage host (execute 0 p) s id control
  obtain ⟨rest, h⟩ := seen
  rw [← h, ContLinear.resumes_append, ContLinear.creates_append] at used
  rw [← h, ContLinear.creates_append] at bound
  omega

theorem normal_linearity (p : Code false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ) (id : Nat) :
    let r := report host (execute 0 p) s control
    ∀ v, r.result = some (.ok v) → 0 < creates id r.events →
      creates id r.events = 1 ∧ resumes id r.events = 1 := by
  intro r v success created
  obtain ⟨bound, _, normal⟩ := closed_usage host (execute 0 p) s id control
  change creates id r.events ≤ 1 at bound
  have one := Nat.le_antisymm bound created
  exact ⟨one, (normal v success).trans one⟩

open EffectHandlers.Polymorphic in
/-- Masking a callback's row at one invocation stage leaves both clause
stages outside the mask, including operations performed after resumption. -/
theorem handle_admits (env : Actuals) (keys : List String) (body : Code false)
    (pre : String → List Val → Code true)
    (post : String → List Val → Answer → Val → Code false)
    (inner : Scheme) (effects : String → Scheme)
    (bodyOK : Admits (instantiate env inner) body)
    (clausesOK : ∀ key args, canRequest inner key = true → key ∈ keys →
      Admits (instantiate env (effects key)) (pre key args) ∧
      ∀ reply x, Admits (instantiate env (effects key)) (post key args reply x)) :
    Admits (instantiate env (handled keys inner effects))
      (.handle keys.contains pre post body .done) :=
  ⟨_, _, bodyOK, fun key args mem hit =>
    clausesOK key args (request_bound mem) (List.contains_iff_mem.mp hit),
    substitution_bound env keys inner effects, fun _ => trivial⟩

namespace Examples

private def text : Val → String
  | .str s => s
  | _ => ""

private def first : List Val → Val
  | [v] => v
  | _ => .unit

/-- Two calls at the same handler depth return Unit. The enclosing body
returns a String that each pending clause extends after printing its tag. -/
def wrap : Code false :=
  .handle (· == "Wrap.tag")
    (fun _ args => .resume 3 .unit (first args))
    (fun _ _ reply answer =>
      .ask (.print (text reply.saved)) (fun _ => .done (.str (text answer ++ text reply.saved))))
    (.perform 1 "Wrap.tag" [.str "A"] fun _ =>
      .perform 2 "Wrap.tag" [.str "B"] fun _ =>
        .ask (.print "body") (fun _ => .done (.str "body"))) .done

theorem wrap_checked : Admits [.host .print] wrap ∧ Closed [.host .print] := by
  refine ⟨⟨[.operation "Wrap.tag", .host .print], fun _ => [.host .print], ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [Admits, Request.effect, residual, Closed]

theorem lifo :
    let r := report HostEffects.handle (execute 0 wrap) {}
    r.events = [.create 0 1, .resume 0 3 .unit, .create 1 2, .resume 1 3 .unit,
      .host (.print "body") none (.ok ()), .host (.print "B") none (.ok ()),
      .host (.print "A") none (.ok ())] ∧
    r.result = some (.ok (.str "bodyBA")) := by
  exact ⟨rfl, rfl⟩

/-- Failure in the resumed body skips both pending postprocessors. -/
theorem body_failure (reason : String) :
    let start : HostEffects.World := {schedule := [{fault := some (.writePrefix 1 reason)}]}
    let r := report HostEffects.handle (execute 0 wrap) start
    r.events = [.create 0 1, .resume 0 3 .unit, .create 1 2, .resume 1 3 .unit,
      .host (.print "body") none (.error reason)] ∧
    r.result = some (.error reason) := by
  exact ⟨rfl, rfl⟩

/-- Failure of the newest postprocessor skips every older one. -/
theorem post_failure (reason : String) :
    let start : HostEffects.World := {schedule := [{}, {fault := some (.writePrefix 1 reason)}]}
    let r := report HostEffects.handle (execute 0 wrap) start
    r.events = [.create 0 1, .resume 0 3 .unit, .create 1 2, .resume 1 3 .unit,
      .host (.print "body") none (.ok ()), .host (.print "B") none (.error reason)] ∧
    r.result = some (.error reason) := by
  exact ⟨rfl, rfl⟩

/-- The body sees its innermost handler. The postprocessor sends a closure
to the outer handler under the same key. That handler returns the closure. -/
def nested (f : Val) : Code false :=
  .handle (· == "Callback.use") (fun _ args => .resume 4 (first args))
    (fun _ _ _ x => .done x)
    (.handle (· == "Callback.use") (fun _ _ => .resume 2 f)
      (fun _ _ _ x => .perform 3 "Callback.use" [x] .done)
      (.perform 1 "Callback.use" [.fnVal "fallback"] .done) .done) .done

theorem shadow_and_restore (path : String) :
    let f := Val.closed (.fnVal "write") (.str path)
    let r := report HostEffects.handle (execute 0 (nested f)) {}
    r.events = [.create 0 1, .resume 0 2 f, .create 1 3, .resume 1 4 f] ∧
    r.result = some (.ok f) := by
  exact ⟨rfl, rfl⟩

end Examples

/-! The tail-only semantics embeds into the split-clause semantics. The
embedding uses an identity postprocessor and preserves the existing row
derivation and observations for every program in the earlier fragment. -/
namespace Tail
open EffectHandlers (Program Pending Clauses)
open ContLinear (Slot)

/-- Each tail-resume clause passes the final answer through unchanged. -/
def embed : Program b → Code b
  | .done v => .done v
  | .resume site v => .resume site v
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun r => embed (next r)) site
  | .perform site key args next => .perform site key args (fun r => embed (next r))
  | .handle m c body next =>
    .handle m (fun key args => embed (c key args)) (fun _ _ _ x => .done x)
      (embed body) (fun r => embed (next r))

theorem preserves_row (p : Program b) (row : Row) (ok : EffectHandlers.Admits row p) :
    Admits row (embed p) := by
  induction p generalizing row with
  | done | resume | failed | cutoff => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih => exact ⟨ok.1, fun x => ih x row (ok.2 x)⟩
  | handle m c body next p h k =>
    obtain ⟨inner, effects, bodyOK, clausesOK, sub, nextOK⟩ := ok
    exact ⟨inner, effects, h inner bodyOK, fun key args mem selected =>
      ⟨p key args _ (clausesOK key args mem selected), fun _ _ => trivial⟩,
      sub, fun x => k x row (nextOK x)⟩

/-- Flatten an old scoped computation into token operations followed by k. -/
private def plug (t : Pending b) (k : Val → Flow d m) : Flow d (m + b.toNat) :=
  match t with
  | .done v => k v
  | .resume site v => .transfer site v (k v)
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q next site => .ask q (fun x => plug (next x) k) site
  | .perform site key args next => .request site key args (fun x => plug (next x) k)
  | .scope site child next => .create site (plug child (fun x => plug (next x) k))

private def finish (v : Val) : Flow d d := .done {value := v}

private theorem bind_plug (t : Pending b) (k : Val → Flow d m) (f : Answer → Flow e d) :
    bind (plug t k) f = plug t (fun x => bind (k x) f) := by
  induction t generalizing m with
  | done | resume | failed | cutoff => rfl
  | ask _ _ _ ih | perform _ _ _ _ ih => simp [plug, bind, ih]
  | scope _ _ _ a z =>
    simp [plug, bind]
    erw [a]
    simp [z]

private theorem plug_seq (t : Pending a) (next : Val → Pending b) (k : Val → Flow d m)
    (h : a = false) :
    plug (EffectHandlers.seq t next h) k =
      plug (h ▸ t : Pending false) (m := m + b.toNat) (fun x => plug (next x) k) := by
  induction t with
  | done | failed | cutoff => cases h; rfl
  | resume => contradiction
  | ask _ _ _ ih | perform _ _ _ _ ih | scope _ _ _ _ ih =>
    cases h
    simp [EffectHandlers.seq, plug, ih]

private def frame (m : Select) (c : Clauses (Pending true)) : Frame d :=
  ⟨m, fun key args _ => plug (c key args) finish, fun _ _ _ x => finish x.value⟩

private theorem discharge_plug (m : Select) (c : Clauses (Pending true)) (t : Pending b)
    (k : Val → Flow d n)
    (clean : ∀ x, bind (discharge (frame m c) (k x)) (fun a => finish a.value) =
      discharge (frame m c) (k x)) :
    discharge (frame m c) (plug t k) =
      plug (EffectHandlers.discharge m c t) (fun x => discharge (frame m c) (k x)) := by
  induction t generalizing n with
  | done | resume | failed | cutoff => rfl
  | ask _ _ _ ih => simp [plug, discharge, EffectHandlers.discharge, ih _ k clean]
  | perform site key args next ih =>
    have sel : (frame (d := d) m c).selects key = m key := rfl
    cases h : m key <;> simp [plug, discharge, EffectHandlers.discharge, sel, h, ih _ k clean]
    have pre : (frame (d := d) m c).pre key args = fun _ => plug (c key args) finish := rfl
    have post : (frame (d := d) m c).post key args =
        fun _ x => finish x.value := rfl
    simp only [pre, post, bind_plug, clean]
    erw [bind_plug]
    rfl
  | scope site child next a z =>
    erw [plug, discharge, EffectHandlers.discharge, plug, a]
    · simp [z _ k clean]
    · intro x
      rw [z x k clean, bind_plug]
      simp [clean]

private theorem flatten (p : Program b) (n : Nat) :
    interpret n (embed p) = plug (EffectHandlers.interpret p) (finish (d := n)) := by
  induction p generalizing n with
  | done | resume | failed | cutoff => rfl
  | ask _ _ _ ih | perform _ _ _ _ ih =>
    simp [embed, interpret, EffectHandlers.interpret, plug, ih]
  | @handle b m c body next p h k =>
    let d := n + b.toNat
    let old := fun key args => EffectHandlers.interpret (c key args)
    simp only [embed, interpret, EffectHandlers.interpret, p, h, k]
    change bind (discharge (frame (d := d) m old) (plug (EffectHandlers.interpret body) finish))
      (fun x => plug (EffectHandlers.interpret (next x.value)) finish) = _
    erw [discharge_plug _ _ _ _ (fun _ => rfl), bind_plug, plug_seq]
    rfl

private def tokens : {b : Bool} → Slot b → List Nat → List Nat
  | false, _, base => base
  | true, token, base => token :: base

private def continueWith (host : Handler σ) (base : List Nat) (control : ControlObserver σ)
    (k : Val → Flow 0 n) (r : Report σ) : Report σ :=
  match r.result with
  | some (.ok v) => .prepend r.events (observe host (k v) base r.nextId r.state control)
  | _ => r

private theorem continue_prepend (host : Handler σ) (base : List Nat) (control : ControlObserver σ)
    (k : Val → Flow 0 n) (r : Report σ) (es : List Event) :
    continueWith host base control k (.prepend es r) =
      .prepend es (continueWith host base control k r) := by
  unfold continueWith
  simp only [Report.prepend]
  cases h : r.result with
  | none => simp [h]
  | some v => cases v <;> simp [h, List.append_assoc]

private theorem observe_plug (host : Handler σ) (control : ControlObserver σ)
    (t : Pending b) (slot : Slot b) (base : List Nat) (next : Nat) (s : σ)
    (k : Val → Flow 0 n) :
    observe host (plug t k) (tokens (b := b) slot base) next s control =
      continueWith host base control k
        (ContLinear.observe host (EffectHandlers.resolve [] t) slot next s control) := by
  induction t generalizing n base next s with
  | done | resume | failed | cutoff | perform => rfl
  | ask q send site ih =>
    cases h : host q s with
    | mk reply state =>
      cases reply with
      | error e => simp [plug, observe, EffectHandlers.resolve, ContLinear.observe, h, continueWith]
      | ok x =>
        simp [plug, observe, EffectHandlers.resolve, ContLinear.observe, h, continue_prepend, ih]
  | scope site child after a z =>
    rw [plug, observe, EffectHandlers.resolve, ContLinear.observe]
    split
    case isFalse => rfl
    erw [a next (tokens slot base) (next+1) (control (.create next) s)]
    generalize hr : ContLinear.observe host (EffectHandlers.resolve [] child)
      next (next+1) (control (.create next) s) control = r
    cases h : r.result with
    | none => simp [h, continueWith, Report.prepend]
    | some ans =>
      cases ans with
      | error e => simp [h, continueWith, Report.prepend]
      | ok v =>
        simp only [h, continue_prepend]
        erw [← z]
        simp [continueWith, h, Report.prepend]

/-- The independent tail-only observer uses a scoped child evaluation. Its
reports agree with the explicit token stack and identity postprocessors,
including cutoff, failure and exhaustion of the identifier supply. -/
theorem preserves_observations (p : Program false) (host : Handler σ) (s : σ)
    (control : ControlObserver σ := passive) :
    report host (execute 0 (embed p)) s control =
      ContLinear.report host (EffectHandlers.execute [] p) s control := by
  rw [lowering_correct, EffectHandlers.lowering_correct, flatten]
  unfold report ContLinear.report
  refine (observe_plug host control (EffectHandlers.interpret p) () [] 0 s
    (finish (d := 0))).trans ?_
  generalize ContLinear.observe host (EffectHandlers.resolve [] (EffectHandlers.interpret p))
    () 0 s control = r
  cases h : r.result with
  | none => simp [continueWith, h]
  | some v =>
    cases v <;> simp [continueWith, h, finish, observe, Report.prepend]
    rw [← h]

end Tail

#print axioms Tail.preserves_row
#print axioms Tail.preserves_observations
#print axioms Clause.split_correct
#print axioms Clause.run_match
#print axioms lowering_correct
#print axioms enter_handle
#print axioms dispatch_correct
#print axioms row_sound
#print axioms handle_admits
#print axioms handled_execution
#print axioms prefix_linearity
#print axioms normal_linearity
#print axioms same_world
#print axioms Examples.wrap_checked
#print axioms Examples.lifo
#print axioms Examples.body_failure
#print axioms Examples.post_failure
#print axioms Examples.shadow_and_restore

end Risp.DeepHandlers
