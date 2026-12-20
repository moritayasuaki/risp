import DeepHandlers

/-!
Mutually recursive handler computations. A call key may contain a function
identifier, a closure environment and all arguments. A call returns an
ordinary value to its caller, which can own a live continuation. Only calls
consume unfolding depth. No static bound on depth or assumption that calls
terminate is required.
-/
namespace Risp.HandlerRecursion
open IOCompiler (Val)
open IOEffects (Request Reply Handler)
open EffectHandlers (Select Row Closed residual Permitted)
open DeepHandlers (Code Flow Frame Answer Admits interpret execute discharge report)
open ContLinear (ControlObserver Report Usage Event)

/-- A finite approximation can be extended only at a cutoff. In particular
a failed computation is already complete. The same reply is supplied to
both branches of every interaction. -/
inductive Refines : {d n : Nat} → Flow d n → Flow d n → Prop where
  | cutoff {x : Flow d n} : Refines .cutoff x
  | done {a : Answer} : Refines (Flow.done (out := d) a) (.done a)
  | failed {e : String} : Refines (Flow.failed (out := d) (n := n) e) (.failed e)
  | ask {q : Request} {f g : Reply q → Flow d n} {site : Option Nat} :
      (∀ r, Refines (f r) (g r)) → Refines (.ask q f site) (.ask q g site)
  | request {a k xs} {f g : Val → Flow d n} :
      (∀ r, Refines (f r) (g r)) → Refines (.request a k xs f) (.request a k xs g)
  | create {a} {t u : Flow d (n+1)} :
      Refines t u → Refines (.create a t) (.create a u)
  | transfer {a v} {t u : Flow d n} :
      Refines t u → Refines (.transfer a v t) (.transfer a v u)

theorem Refines.refl (x : Flow d n) : Refines x x := by
  induction x <;> constructor <;> assumption

theorem Refines.trans {x y z : Flow d n} (xy : Refines x y) (yz : Refines y z) :
    Refines x z := by
  induction xy with
  | cutoff => exact .cutoff
  | done | failed => cases yz; constructor
  | ask _ ih | request _ ih =>
    cases yz
    constructor
    exact fun v => ih v (by apply_assumption)
  | create _ ih | transfer _ ih => cases yz; constructor; apply ih; assumption

theorem Refines.bind {x y : Flow m n} {f g : Answer → Flow d m}
    (xy : Refines x y) (fg : ∀ a, Refines (f a) (g a)) :
    Refines (DeepHandlers.bind x f) (DeepHandlers.bind y g) := by
  induction xy with
  | cutoff => exact .cutoff
  | done => exact fg _
  | failed => exact .failed
  | ask _ ih => exact .ask ih
  | request _ ih => exact .request ih
  | create _ ih => exact .create ih
  | transfer _ ih => exact .transfer ih

theorem Refines.discharge {x y : Flow d n} {f g : Frame d} (xy : Refines x y)
    (sel : f.selects = g.selects)
    (pre : ∀ key args i, Refines (f.pre key args i) (g.pre key args i))
    (post : ∀ key args r v, Refines (f.post key args r v) (g.post key args r v)) :
    Refines (DeepHandlers.discharge f x) (DeepHandlers.discharge g y) := by
  induction xy with
  | cutoff => exact .cutoff
  | done => exact .done
  | failed => exact .failed
  | ask _ ih => exact .ask ih
  | create _ ih => exact .create ih
  | transfer _ ih => exact .transfer ih
  | @request _ _ key args _ _ _ ih =>
    simp only [DeepHandlers.discharge, sel]
    split
    · exact .create ((pre key args _).bind fun r => (ih r.value).bind (post key args r))
    · exact .request ih

/-- More depth preserves all observations. After success *or failure*, the
entire report, including host state and next continuation ID, is fixed. -/
def Extends (r t : Report σ) : Prop :=
  r.events.IsPrefix t.events ∧ (r.result ≠ none → r = t)

theorem Extends.refl (r : Report σ) : Extends r r := ⟨by simp, fun _ => rfl⟩

theorem Extends.prepend {r t : Report σ} (h : Extends r t) (es : List Event) :
    Extends (r.prepend es) (t.prepend es) := by
  obtain ⟨⟨suffix, eq⟩, stable⟩ := h
  refine ⟨⟨suffix, by simp [Report.prepend, eq]⟩, fun finished => ?_⟩
  rw [stable finished]

theorem Refines.observe {x y : Flow 0 n} (xy : Refines x y)
    (host : Handler σ) (stack : List Nat) (next : Nat) (s : σ) (control : ControlObserver σ) :
    Extends (DeepHandlers.observe host x stack next s control)
      (DeepHandlers.observe host y stack next s control) := by
  induction xy generalizing stack next s with
  | cutoff => simp [DeepHandlers.observe, Extends]
  | done | failed | request => exact .refl _
  | @ask _ q f g site h ih =>
    cases hr : host q s with
    | mk r s' =>
      cases r with
      | error e => simp only [DeepHandlers.observe, hr]; exact .refl _
      | ok a =>
        simp only [DeepHandlers.observe, hr]
        exact (ih a stack next s').prepend _
  | create _ ih =>
    simp only [DeepHandlers.observe]
    split
    · exact (ih _ _ _).prepend _
    · exact .refl _
  | transfer _ ih =>
    cases stack with
    | nil => exact .refl _
    | cons _ _ => exact (ih _ _ _).prepend _

theorem refinement (program : Nat → Code false)
    (mono : ∀ i j, i ≤ j → Refines (interpret 0 (program i)) (interpret 0 (program j)))
    {i j : Nat} (le : i ≤ j) (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    Extends (report host (interpret 0 (program i)) s control)
      (report host (execute 0 (program j)) s control) := by
  rw [DeepHandlers.lowering_correct]
  exact (mono i j le).observe host [] 0 s control

/-- Inline an ordinary call into its potentially token-owning caller. The
callee's handlers delimit only the callee, never the return continuation. -/
def plug (p : Code a) (k : Val → Code b) (ord : a = false := by rfl) : Code b :=
  match p with
  | .done v => k v
  | .resume .. => nomatch ord
  | .failed e => .failed e
  | .cutoff => .cutoff
  | .ask q f site => .ask q (fun x => plug (f x) k ord) site
  | .perform site key args f => .perform site key args (fun x => plug (f x) k ord)
  | .handle sel pre post body f => .handle sel pre post body (fun x => plug (f x) k ord)

theorem plug_correct (p : Code a) (k : Val → Code b) (n : Nat) (ord : a = false := by rfl) :
    interpret n (plug p k ord) =
      DeepHandlers.bind (interpret (n + b.toNat) (ord ▸ p : Code false))
        (fun x => interpret n (k x.value)) := by
  induction p with
  | done | failed | cutoff => subst_vars; rfl
  | resume => contradiction
  | ask _ _ _ ih | perform _ _ _ _ ih =>
    subst_vars
    simp [interpret, plug, DeepHandlers.bind, ih]
  | handle _ _ _ _ _ _ _ _ ih =>
    subst_vars
    simp [interpret, plug, DeepHandlers.bind_bind, ih]

theorem plug_admits {p : Code a} {k : Val → Code b} {small big : Row}
    (sub : small ⊆ big) (body : Admits small p) (ret : ∀ v, Admits big (k v))
    (ord : a = false := by rfl) : Admits big (plug p k ord) := by
  induction p with
  | resume => contradiction
  | done => exact ret _
  | failed | cutoff => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih =>
    exact ⟨sub body.1, fun x => ih x (body.2 x) ord⟩
  | handle _ _ _ _ _ _ _ _ ih =>
    obtain ⟨inner, eff, h, cl, mask, after⟩ := body
    exact ⟨inner, eff, h, cl, List.Subset.trans mask sub, fun x => ih x (after x) ord⟩

/-- Calls are allowed anywhere, including in callback bodies and in either
part of a clause. Branches can depend on all previous operation replies. -/
inductive Term (ι : Type) : Bool → Type where
  | done (v : Val) : Term ι false
  | resume (site : Nat) (reply : Val) (saved : Val := .unit) : Term ι true
  | failed (reason : String) : Term ι b
  | ask (q : Request) (next : Reply q → Term ι b) (site : Option Nat := none) : Term ι b
  | perform (site : Nat) (key : String) (args : List Val) (next : Val → Term ι b) : Term ι b
  | handle (selects : Select)
      (pre : String → List Val → Term ι true)
      (post : String → List Val → Answer → Val → Term ι false)
      (body : Term ι false) (next : Val → Term ι b) : Term ι b
  | call (index : ι) (next : Val → Term ι b) : Term ι b

abbrev Calls (ι : Type) := ι → (n : Nat) → Flow n n

def eval (calls : Calls ι) (n : Nat) : Term ι b → Flow n (n + b.toNat)
  | .done v => .done {value := v}
  | .resume i v saved => .transfer i v (.done ⟨v,saved⟩)
  | .failed e => .failed e
  | .ask q next site => .ask q (fun r => eval calls n (next r)) site
  | .perform site key args next => .request site key args (fun r => eval calls n (next r))
  | .handle sel pre post body next =>
    let d := n + b.toNat
    let frame : Frame d :=
      ⟨sel, fun key args i => eval calls i (pre key args),
        fun key args r x => eval calls d (post key args r x.value)⟩
    DeepHandlers.bind (discharge frame (eval calls d body)) (fun x => eval calls n (next x.value))
  | .call i next =>
    DeepHandlers.bind (calls i (n + b.toNat)) (fun x => eval calls n (next x.value))

def inlineCalls (calls : ι → Code false) : Term ι b → Code b
  | .done v => .done v
  | .resume i v saved => .resume i v saved
  | .failed e => .failed e
  | .ask q next site => .ask q (fun r => inlineCalls calls (next r)) site
  | .perform site key args next => .perform site key args (fun r => inlineCalls calls (next r))
  | .handle sel pre post body next =>
    .handle sel (fun key args => inlineCalls calls (pre key args))
      (fun key args r v => inlineCalls calls (post key args r v))
      (inlineCalls calls body) (fun v => inlineCalls calls (next v))
  | .call i next => plug (calls i) (fun v => inlineCalls calls (next v))

theorem eval_mono {f g : Calls ι} (step : ∀ i n, Refines (f i n) (g i n))
    (t : Term ι b) (n : Nat) : Refines (eval f n t) (eval g n t) := by
  induction t generalizing n with
  | done => exact .done
  | resume => exact .transfer .done
  | failed => exact .failed
  | ask _ _ _ ih => exact .ask (fun r => ih r _)
  | perform _ _ _ _ ih => exact .request (fun r => ih r _)
  | call i _ ih => exact (step i _).bind fun x => ih x.value _
  | handle _ _ _ _ _ pre post body next =>
    simp only [eval]
    refine Refines.bind (Refines.discharge (body _) rfl ?_ ?_) fun x => next x.value _
    · exact fun key args i => pre key args i
    · exact fun key args r x => post key args r x.value _

theorem inline_correct {f : Calls ι} {g : ι → Code false}
    (step : ∀ i n, interpret n (g i) = f i n) (t : Term ι b) (n : Nat) :
    interpret n (inlineCalls g t) = eval f n t := by
  induction t generalizing n with
  | done | resume | failed => rfl
  | ask _ _ _ ih | perform _ _ _ _ ih => simp [inlineCalls, interpret, eval, ih]
  | call _ _ ih => simp [inlineCalls, plug_correct, eval, ih, step]
  | handle _ _ _ _ _ pre post body next =>
    simp [inlineCalls, interpret, eval, pre, post, body, next]

/-- A recursive group is checked once, assuming the declared row for each
call. There is no premise about the behavior of its unfoldings. -/
def Within (rows : ι → Row) (row : Row) : Term ι b → Prop
  | .done _ | .resume .. | .failed _ => True
  | .ask q next _ => .host q.effect ∈ row ∧ ∀ r, Within rows row (next r)
  | .perform _ key _ next => .operation key ∈ row ∧ ∀ r, Within rows row (next r)
  | .handle sel pre post body next =>
    ∃ (inner : Row) (eff : String → Row),
      Within rows inner body ∧
      (∀ key args, .operation key ∈ inner → sel key = true →
        Within rows (eff key) (pre key args) ∧
        ∀ r x, Within rows (eff key) (post key args r x)) ∧
      residual sel inner eff ⊆ row ∧
      ∀ r, Within rows row (next r)
  | .call i next => rows i ⊆ row ∧ ∀ r, Within rows row (next r)

theorem inline_admits {rows : ι → Row} {g : ι → Code false}
    (step : ∀ i, Admits (rows i) (g i)) {t : Term ι b} {row : Row}
    (ok : Within rows row t) : Admits row (inlineCalls g t) := by
  induction t generalizing row with
  | done | resume | failed => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih => exact ⟨ok.1, fun r => ih r (ok.2 r)⟩
  | call i _ ih => exact plug_admits ok.1 (step i) (fun r => ih r (ok.2 r))
  | handle _ _ _ _ _ p q h k =>
    obtain ⟨inner, eff, body, clauses, sub, next⟩ := ok
    refine ⟨inner, eff, h body, ?_, sub, fun v => k v (next v)⟩
    intro key args mem sel
    obtain ⟨pre, post⟩ := clauses key args mem sel
    exact ⟨p key args pre, fun r v => q key args r v (post r v)⟩

abbrev Group (ι : Type) := ι → Term ι false

/-- Depth counts simultaneously active recursive calls. Sibling calls get
the same depth budget back when the previous one returns. -/
def source (group : Group ι) : Nat → Calls ι
  | 0 => fun _ _ => .cutoff
  | k+1 => fun i n => eval (source group k) n (group i)

def compile (group : Group ι) : Nat → ι → Code false
  | 0 => fun _ => .cutoff
  | k+1 => fun i => inlineCalls (compile group k) (group i)

/-- A direct recursive call and a compiled call expanded into a handler
stack have the same interaction tree at any ambient token depth. -/
theorem recursive_lowering (group : Group ι) (depth : Nat) (i : ι) (n : Nat) :
    execute n (compile group depth i) = source group depth i n := by
  rw [DeepHandlers.lowering_correct]
  induction depth generalizing i n with
  | zero => rfl
  | succ _ ih => exact inline_correct ih (group i) n

theorem chain (group : Group ι) {a b : Nat} (le : a ≤ b) (i : ι) (n : Nat) :
    Refines (source group a i n) (source group b i n) := by
  induction a generalizing b i n with
  | zero => exact .cutoff
  | succ a ih =>
    cases b with
    | zero => contradiction
    | succ b => exact eval_mono (ih (Nat.le_of_succ_le_succ le)) (group i) n

theorem admits {group : Group ι} {rows : ι → Row}
    (checked : ∀ i, Within rows (rows i) (group i)) (depth : Nat) (i : ι) :
    Admits (rows i) (compile group depth i) := by
  induction depth generalizing i with
  | zero => trivial
  | succ _ ih => exact inline_admits ih (checked i)

section
variable (group : Group ι) (i : ι) (host : Handler σ) (s : σ) (control : ControlObserver σ)

def direct (depth : Nat) := report host (source group depth i 0) s control
def compiled (depth : Nat) := report host (execute 0 (compile group depth i)) s control

theorem agreement : compiled group i host s control = direct group i host s control := by
  funext depth
  simp [compiled, direct, recursive_lowering]

theorem stable {a b : Nat} (le : a ≤ b) :
    Extends (direct group i host s control a) (compiled group i host s control b) := by
  rw [agreement]
  exact (chain group le i 0).observe host [] 0 s control

/-- Even if the two runs have unrelated depth budgets, any two completed
runs of the entry agree on the whole report, including partial I/O. -/
theorem unique_result {a b : Nat}
    (src : (direct group i host s control a).result ≠ none)
    (tgt : (compiled group i host s control b).result ≠ none) :
    direct group i host s control a = compiled group i host s control b := by
  rcases Nat.le_total a b with le | le
  · exact (stable group i host s control le).2 src
  · rw [agreement] at tgt ⊢
    have back := stable group i host s control le
    rw [agreement] at back
    exact (back.2 tgt).symm

/-- A finite observation of a potentially nonterminating execution. -/
def Observed (run : Nat → Report σ) (es : List Event) : Prop :=
  ∃ depth, es.IsPrefix (run depth).events

theorem same_observations (es : List Event) :
    Observed (direct group i host s control) es ↔ Observed (compiled group i host s control) es := by
  rw [agreement]

theorem prefix_safe {rows : ι → Row}
    (checked : ∀ j, Within rows (rows j) (group j)) (closed : Closed (rows i))
    {es : List Event}
    (seen : Observed (direct group i host s control) es ∨
      Observed (compiled group i host s control) es) :
    (∀ e ∈ es, Permitted (rows i) e) ∧ (∀ id, ContLinear.resumes id es ≤ 1) := by
  rw [same_observations, or_self] at seen
  obtain ⟨depth, seenAt⟩ := seen
  obtain ⟨_,_,_,bound,_⟩ := DeepHandlers.handled_execution _ _ (admits checked depth i)
    closed host s control
  exact ⟨fun e mem => bound e (seenAt.subset mem),
    DeepHandlers.prefix_linearity _ host s control es seenAt⟩

theorem checked_execution {rows : ι → Row}
    (checked : ∀ j, Within rows (rows j) (group j)) (closed : Closed (rows i)) (depth : Nat) :
    let t := execute 0 (compile group depth i)
    let r := compiled group i host s control depth
    DeepHandlers.Resolved t ∧ DeepHandlers.Resolved (source group depth i 0) ∧
    r = direct group i host s control depth ∧
    (∀ e ∈ r.events, Permitted (rows i) e) ∧ ∀ id, Usage id r := by
  obtain ⟨resolved,_,_,bound,usage⟩ := DeepHandlers.handled_execution _ _ (admits checked depth i)
    closed host s control
  exact ⟨resolved, recursive_lowering group depth i 0 ▸ resolved,
    congrFun (agreement group i host s control) depth, bound, usage⟩
end


/-- A sufficient termination check. It examines all call sites, including
calls before and after a resumption. A rank is a positive depth bound. -/
def Smaller (rank : ι → Nat) (bound : Nat) : Term ι b → Prop
  | .done _ | .resume .. | .failed _ => True
  | .ask _ next _ => ∀ r, Smaller rank bound (next r)
  | .perform _ _ _ next => ∀ r, Smaller rank bound (next r)
  | .handle _ pre post body next =>
    (∀ k args, Smaller rank bound (pre k args)) ∧
    (∀ k args r v, Smaller rank bound (post k args r v)) ∧
    Smaller rank bound body ∧ ∀ r, Smaller rank bound (next r)
  | .call i next => rank i < bound ∧ ∀ r, Smaller rank bound (next r)

def Ranked (group : Group ι) (rank : ι → Nat) : Prop :=
  ∀ i, 0 < rank i ∧ Smaller rank (rank i) (group i)

def Total : Flow d n → Prop
  | .cutoff => False
  | .done _ | .failed _ => True
  | .create _ t | .transfer _ _ t => Total t
  | .ask _ f _ => ∀ r, Total (f r)
  | .request _ _ _ f => ∀ r, Total (f r)

theorem Total.bind {t : Flow m n} {f : Answer → Flow d m}
    (body : Total t) (next : ∀ r, Total (f r)) : Total (DeepHandlers.bind t f) := by
  induction t with
  | done => exact next _
  | failed => trivial
  | cutoff => exact body
  | create _ _ ih | transfer _ _ _ ih => exact ih body
  | ask _ _ _ ih | request _ _ _ _ ih => exact fun v => ih v (body v)

theorem Total.discharge {t : Flow d n} {f : Frame d} (body : Total t)
    (pre : ∀ k args i, Total (f.pre k args i)) (post : ∀ k args r v, Total (f.post k args r v)) :
    Total (DeepHandlers.discharge f t) := by
  induction t with
  | done | failed => trivial
  | cutoff => exact body
  | create _ _ ih | transfer _ _ _ ih => exact ih body
  | ask _ _ _ ih => exact fun v => ih v (body v)
  | request _ k args _ ih =>
    rw [DeepHandlers.discharge]
    split
    · exact (pre k args _).bind fun r => (ih r.value (body _)).bind (post k args r)
    · exact fun v => ih v (body v)

theorem Total.observe {t : Flow 0 n} (tot : Total t)
    (host : Handler σ) (stack : List Nat) (next : Nat) (s : σ) (ctrl : ControlObserver σ) :
    (DeepHandlers.observe host t stack next s ctrl).result ≠ none := by
  induction t generalizing stack next s with
  | cutoff => exact False.elim tot
  | done | failed | request => simp [DeepHandlers.observe]
  | create _ _ ih =>
    rw [DeepHandlers.observe]
    split
    · exact ih tot _ _ _
    · simp
  | transfer _ _ _ ih =>
    cases stack with
    | nil => simp [DeepHandlers.observe]
    | cons _ _ => exact ih tot _ _ _
  | ask q _ _ ih =>
    cases h : host q s with
    | mk ans s' =>
      cases ans with
      | error => simp [DeepHandlers.observe,h]
      | ok v => simpa [DeepHandlers.observe,h,Report.prepend] using ih v (tot v) stack next s'

theorem total_eval {calls : Calls ι} {t : Term ι b} {rank : ι → Nat} {bound : Nat}
    (ok : Smaller rank bound t)
    (step : ∀ i, rank i < bound → ∀ n, Total (calls i n)) (n : Nat) :
    Total (eval calls n t) := by
  induction t generalizing n with
  | done | resume | failed => trivial
  | ask _ _ _ ih | perform _ _ _ _ ih => exact fun v => ih v (ok v) _
  | call i _ ih => exact (step i ok.1 _).bind (fun x => ih x.value (ok.2 x.value) _)
  | handle _ _ _ _ _ p q h k =>
    obtain ⟨pre, post, body, next⟩ := ok
    simp only [eval]
    refine Total.bind (Total.discharge (h body _) ?_ ?_) (fun x => k x.value (next _) _)
    · exact fun key args i => p key args (pre key args) i
    · exact fun key args r v => q key args r v.value (post key args r v.value) _

theorem total_source {group : Group ι} {rank : ι → Nat} (ranked : Ranked group rank)
    {depth : Nat} {i : ι} (bound : rank i ≤ depth) (n : Nat) :
    Total (source group depth i n) := by
  induction depth generalizing i n with
  | zero => exact False.elim (Nat.not_lt_of_ge bound (ranked i).1)
  | succ depth ih =>
    exact total_eval (ranked i).2 (fun j lt => ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound))) n

/-- Every host execution of a ranked group finishes, possibly with an
error. At the declared bound the report already equals every deeper run. -/
theorem termination {group : Group ι} {rank : ι → Nat} (ranked : Ranked group rank)
    {depth : Nat} {i : ι} (bound : rank i ≤ depth)
    (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    let r := direct group i host s control (rank i)
    r.result ≠ none ∧ compiled group i host s control depth = r := by
  have done := (total_source ranked (Nat.le_refl (rank i)) 0).observe host [] 0 s control
  exact ⟨done, ((stable group i host s control bound).2 done).symm⟩

namespace Example
/-- The producer recursively invokes the operation on a captured writer.
A handler calls the writer while it owns the continuation, then logs the
label after resuming. The producer's row remains open until installation. -/
inductive Call where
  | main (path : String) (count : Nat)
  | loop (writer : Val) (count : Nat)
  | invoke (closure : Val) (text : String)

def label : List Val → String
  | [_, .str text] => text
  | _ => ""

def writer : Group Call
  | .main path n =>
    .handle (· == "Log.send")
      (fun _ args => .call (.invoke (args.headD .unit) (label args)) (fun v => .resume 2 v))
      (fun _ args _ result => .ask (.eprint (label args)) (fun _ => .done result))
      (.call (.loop (.closed (.fnVal "writer") (.str path)) n) .done) .done
  | .loop _ 0 => .done .unit
  | .loop f (n+1) =>
    .perform 1 "Log.send" [f, .str (toString n)] (fun _ => .call (.loop f n) .done)
  | .invoke (.closed (.fnVal "writer") (.str path)) text =>
    .ask (.writeFile path text) (fun _ => .done .unit)
  | .invoke .. => .failed "invalid writer"

def rows : Call → Row
  | .main .. => [.host .writeFile, .host .eprint]
  | .loop .. => [.operation "Log.send"]
  | .invoke .. => [.host .writeFile]

theorem writer_checked (c : Call) : Within rows (rows c) (writer c) := by
  cases c with
  | main =>
    refine ⟨[.operation "Log.send"], fun _ => [.host .writeFile, .host .eprint], ?_, ?_, ?_, ?_⟩
    all_goals simp [rows, Within, Request.effect, residual]
  | loop _ n => cases n <;> simp [writer, rows, Within]
  | invoke f text =>
    unfold writer
    split <;> first | contradiction | simp [rows, Within, Request.effect]

theorem writer_safe (path : String) (n : Nat) (world : HostEffects.World) {es : List Event}
    (h : Observed (compiled writer (.main path n) HostEffects.handle world ContLinear.passive) es) :
    (∀ e ∈ es, Permitted [.host .writeFile, .host .eprint] e) ∧
      ∀ id, ContLinear.resumes id es ≤ 1 :=
  prefix_safe writer _ _ _ _ writer_checked (by simp [Closed, rows]) (.inr h)

def rank : Call → Nat
  | .main _ n => n+2
  | .loop _ n => n+1
  | .invoke .. => 1

theorem writer_ranked : Ranked writer rank := by
  intro c
  cases c with
  | main => simp [writer, rank, Smaller]
  | loop f n => cases n <;> simp [writer, rank, Smaller]
  | invoke f text =>
    unfold writer
    split <;> first | contradiction | simp [rank, Smaller]

theorem writer_bound (path : String) {n m : Nat} (le : n ≤ m) (world : HostEffects.World) :
    let r := direct writer (.main path n) HostEffects.handle world ContLinear.passive (n+2)
    r.result ≠ none ∧
      compiled writer (.main path n) HostEffects.handle world ContLinear.passive (m+2) = r :=
  termination (i := .main path n) writer_ranked (Nat.add_le_add_right le 2)
    HostEffects.handle world ContLinear.passive

private def produced (f : Val) : Nat → Flow 0 0
  | 0 => .done {value := .unit}
  | n+1 => .request 1 "Log.send" [f, .str (toString n)] (fun _ => produced f n)

private theorem produced_returns (f : Val) (n : Nat) :
    DeepHandlers.bind (produced f n) (fun x => .done {value := x.value}) = produced f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [produced, DeepHandlers.bind, ih]

private theorem loop_eq (f : Val) (n : Nat) :
    source writer (n+1) (.loop f n) 0 = produced f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [source.eq_2 writer (n+1)]
    simp only [writer, eval, produced]
    exact congrArg (Flow.request 1 "Log.send" [f, .str (toString n)]) (funext fun _ =>
      (congrArg (fun t : Flow 0 0 =>
        DeepHandlers.bind t (fun x => .done {value := x.value})) ih).trans (produced_returns f n))

/-- The writer sends n-1 through 0 to the same file in decreasing order.
A successful suffix logs each number to stderr in increasing order. -/
def written (path : String) : Nat → Flow 0 0
  | 0 => .done {value := .unit}
  | n+1 => .create 1 (.ask (.writeFile path (toString n)) (fun _ =>
      .transfer 2 .unit (DeepHandlers.bind (written path n)
        (fun x => .ask (.eprint (toString n)) (fun _ => .done {value := x.value}) none))) none)

private theorem written_returns (path : String) (n : Nat) :
    DeepHandlers.bind (written path n) (fun x => .done {value := x.value}) = written path n := by
  cases n with
  | zero => rfl
  | succ n => simp [written, DeepHandlers.bind, DeepHandlers.bind_bind]

private theorem invoke_bound (f : Val) (text : String) (m d : Nat) :
    source writer (m+1) (.invoke f text) d = source writer 1 (.invoke f text) d := by
  rw [source.eq_2 writer m, source.eq_2 writer 0]
  dsimp only
  unfold writer
  split <;> first | contradiction | rfl

private def writerFrame : Frame 0 :=
  ⟨(· == "Log.send"),
   fun _ args i => DeepHandlers.bind
     (source writer 1 (.invoke (args.headD .unit) (label args)) (i+1))
     (fun x => .transfer 2 x.value (.done {value := x.value})),
   fun _ args _ x => .ask (.eprint (label args)) (fun _ => .done {value := x.value}) none⟩

private theorem discharge_writer (path : String) (n : Nat) :
    discharge writerFrame (produced (.closed (.fnVal "writer") (.str path)) n) = written path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [produced, discharge]
    simp only [ih]
    rfl

theorem writer_exact (path : String) (n : Nat) :
    execute 0 (compile writer (n+2) (.main path n)) = written path n := by
  rw [recursive_lowering, source.eq_2 writer (n+1)]
  simp only [writer, eval, invoke_bound]
  let f := Val.closed (.fnVal "writer") (.str path)
  change DeepHandlers.bind (discharge writerFrame
    (DeepHandlers.bind (source writer (n+1) (.loop f n) 0) (fun x => .done {value := x.value})))
    (fun x => .done {value := x.value}) = _
  rw [loop_eq, produced_returns, discharge_writer, written_returns]

end Example

#print axioms recursive_lowering
#print axioms stable
#print axioms unique_result
#print axioms prefix_safe
#print axioms checked_execution
#print axioms termination
#print axioms Example.writer_bound
#print axioms Example.writer_exact
end Risp.HandlerRecursion
