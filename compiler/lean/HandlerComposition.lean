import HandlerRecursion

/-!
Compositional lowering for lexical, one-shot handlers. Source terms are
indexed by an upper bound on their escaping effects. A clause binds the
value of its prefix in lexical scope across a call of the continuation.
Only the target builds a frame with a saved environment and a deferred
action. Operation arguments, replies and local values may be closures.
-/
namespace Risp.HandlerComposition

open IOCompiler (Val)
open IOEffects (Request Reply Handler)
open EffectHandlers (Label Row Select residual Closed Permitted)
open DeepHandlers (Flow Frame bind)
open HandlerRecursion (Within Calls eval)

variable {ι : Type} {rows : ι → Row}

/-- Both branches of a handler clause are ordinary computations. The prefix
can perform requests or install handlers even while its own token is live.
The response computes the resume site and value from the lexical locals.
The last argument of the suffix is the answer of the resumed computation. -/
inductive Term (rows : ι → Row) : Row → Type where
  | ret (v : Val) : Term rows []
  | fail (why : String) : Term rows []
  | call (i : ι) : Term rows (rows i)
  | ask (q : Request) (read : Reply q → Val) (site : Option Nat := none) :
      Term rows [.host q.effect]
  | perform (site : Nat) (key : String) (args : List Val) : Term rows [.operation key]
  | letIn (first : Term rows r) (next : Val → Term rows s) : Term rows (r ++ s)
  | scope (selects : Select) (body : Term rows inner)
      {pre post : String → Row}
      (start : (key : String) → List Val → Term rows (pre key))
      (respond : String → List Val → Val → Nat × Val)
      (finish : (key : String) → List Val → Val → Val → Term rows (post key)) :
      Term rows (residual selects inner (fun key => pre key ++ post key)).eraseDups
  | widen (term : Term rows r) (sub : r ⊆ s) : Term rows s

/-- Directly call the suspended body, with the matching scope reinstalled.
Misses leave the request open. Prefix and suffix run in the outer scope.
No frame representation or saved-value layout is used here. -/
def lexical (selects : Select)
    (start : String → List Val → (i : Nat) → Flow (i+1) (i+1))
    (respond : String → List Val → Val → Nat × Val)
    (finish : String → List Val → Val → Val → Flow d d) :
    Flow d n → Flow d n
  | .done x => .done x
  | .cutoff => .cutoff
  | .failed e => .failed e
  | .ask q next site => .ask q (fun x => lexical selects start respond finish (next x)) site
  | .create i t => .create i (lexical selects start respond finish t)
  | .transfer i v t => .transfer i v (lexical selects start respond finish t)
  | .request site key args next =>
    if selects key then
      .create site (bind (start key args n) fun env =>
        let (whereAt,v) := respond key args env.value
        .transfer whereAt v (bind (lexical selects start respond finish (next v))
          fun answer => finish key args env.value answer.value))
    else .request site key args (fun x => lexical selects start respond finish (next x))

def direct (calls : Calls ι) (n : Nat) : Term rows r → Flow n n
  | .ret v => .done ⟨v,.unit⟩
  | .fail why => .failed why
  | .call i => bind (calls i n) (fun x => .done ⟨x.value,.unit⟩)
  | .ask q read site => .ask q (fun x => .done ⟨read x,.unit⟩) site
  | .perform site key args => .request site key args (fun v => .done ⟨v,.unit⟩)
  | .letIn first next => bind (direct calls n first) (fun x => direct calls n (next x.value))
  | .scope selects body start respond finish =>
    let result := lexical selects (fun key args i => direct calls (i+1) (start key args)) respond
      (fun key args env x => direct calls n (finish key args env x)) (direct calls n body)
    bind result (fun x => .done ⟨x.value,.unit⟩)
  | .widen t _ => direct calls n t

/-- Compile in a continuation context. Only the designated exit of the
prefix can consume its token. A nested handler cannot access that token. -/
def compile (t : Term rows r) (k : Val → HandlerRecursion.Term ι b) : HandlerRecursion.Term ι b :=
  match t with
  | .ret v => k v
  | .fail why => .failed why
  | .call i => .call i k
  | .ask q read site => .ask q (fun x => k (read x)) site
  | .perform site key args => .perform site key args k
  | .letIn first next => compile first (fun x => compile (next x) k)
  | .scope selects body start respond finish =>
    .handle selects
      (fun key args => compile (start key args) fun env =>
        let (site,v) := respond key args env
        .resume site v env)
      (fun key args reply answer => compile (finish key args reply.saved answer) .done)
      (compile body .done) k
  | .widen u _ => compile u k

/-- Implement a lexical clause by splitting the token transfer from the
answer transformer. The lemma permits any number of requests and arbitrary
outer live tokens, including requests forwarded by inner scopes. -/
theorem split_scope (selects : Select)
    (start : String → List Val → (i : Nat) → Flow (i+1) (i+1))
    (respond : String → List Val → Val → Nat × Val)
    (finish : String → List Val → Val → Val → Flow d d)
    (body : Flow d n) :
    let f : Frame d := ⟨selects, fun key args i =>
      bind (start key args i) fun env =>
        let (site,v) := respond key args env.value
        .transfer site v (.done ⟨v,env.value⟩),
      fun key args r x => finish key args r.saved x.value⟩
    DeepHandlers.discharge f body = lexical selects start respond finish body := by
  induction body with
  | done | failed | cutoff => rfl
  | ask _ _ _ ih | create _ _ ih | transfer _ _ _ ih =>
    simp only [DeepHandlers.discharge, lexical, ih]
  | request site key args next ih =>
    cases h : selects key <;>
      simp only [DeepHandlers.discharge, lexical, h, Bool.false_eq_true, ↓reduceIte,
        DeepHandlers.bind_bind, DeepHandlers.bind, ih]

variable (calls : Calls ι)

/-- Ordinary term results do not carry private frame state. -/
theorem ordinary (t : Term rows r) (n : Nat) :
    bind (direct calls n t) (fun x => .done ⟨x.value,.unit⟩) = direct calls n t := by
  induction t with
  | ret | fail | ask | perform => rfl
  | call => simp only [direct, DeepHandlers.bind_bind, DeepHandlers.bind]
  | letIn _ _ _ ih => simp only [direct, DeepHandlers.bind_bind, ih]
  | scope => simp only [direct, DeepHandlers.bind_bind, DeepHandlers.bind]
  | widen _ _ ih => exact ih

/-- A compiler context can itself own a token. The equality precedes
choice of a host, input, control observer, token names or enclosing scopes. -/
theorem compile_correct (t : Term rows r) (k : Val → HandlerRecursion.Term ι b) (n : Nat) :
    eval calls n (compile t k) =
      bind (direct calls (n + b.toNat) t) (fun x => eval calls n (k x.value)) := by
  induction t generalizing b n with
  | ret | fail | ask | perform => rfl
  | call => simp only [compile, eval, direct, DeepHandlers.bind_bind, DeepHandlers.bind]
  | letIn _ _ first next =>
    simp only [compile, direct, first, next, DeepHandlers.bind_bind]
  | widen _ _ ih => exact ih k n
  | scope selects body start respond finish bh sh fh =>
    have body_eq (m : Nat) : eval calls m (compile body .done) = direct calls m body := by
      rw [bh]
      exact ordinary calls body m
    have finish_eq (key args env v) (m : Nat) :
        eval calls m (compile (finish key args env v) .done) = direct calls m (finish key args env v) := by
      rw [fh]
      exact ordinary calls _ m
    simp only [compile, eval, direct, body_eq, sh,
      finish_eq, DeepHandlers.bind_bind, DeepHandlers.bind, Bool.toNat_true]
    rw [← split_scope]

theorem lower_correct (t : Term rows r) (n : Nat) :
    eval calls n (compile t .done) = direct calls n t := by
  rw [compile_correct calls]
  exact ordinary calls _ _

/-- The inferred row is enough for the compiled code even in a larger
context. A selected key contributes both clause parts, without masking
requests they make to outer scopes. -/
theorem compile_admits (t : Term rows r) (k : Val → HandlerRecursion.Term ι b) (sub : r ⊆ row)
    (tail : ∀ x, Within rows row (k x)) : Within rows row (compile t k) := by
  induction t generalizing b row with
  | ret v => exact tail v
  | fail => trivial
  | call _ => exact ⟨sub, tail⟩
  | ask _ _ _ => exact ⟨sub List.mem_cons_self, fun _ => tail _⟩
  | perform _ _ _ => exact ⟨sub List.mem_cons_self, tail⟩
  | letIn _ _ first next =>
    obtain ⟨l,r⟩ := List.append_subset.mp sub
    exact first _ l fun v => next v _ r tail
  | widen _ h ih => exact ih k (h.trans sub) tail
  | @scope inner selects body pre post start respond finish bh sh fh =>
    refine ⟨inner, fun key => pre key ++ post key, bh _ (List.Subset.refl _) (fun _ => trivial),
      ?_, fun _ h => sub (List.mem_eraseDups.mpr h), tail⟩
    intro key args _ _
    exact ⟨sh key args _ (List.subset_append_left _ _) (fun _ => trivial),
      fun r x => fh key args r.saved x _ (List.subset_append_right _ _) (fun _ => trivial)⟩

theorem lower_admits (t : Term rows r) : Within rows r (compile t .done) :=
  compile_admits _ _ (List.Subset.refl _) (fun _ => trivial)

open DeepHandlers (execute report)
open HandlerRecursion (Extends Observed)

/-- A group can include indirect calls. The index can carry the invoked
function, its captured environment and actual arguments. -/
abbrev Group (rows : ι → Row) := (i : ι) → Term rows (rows i)

def lowerGroup (group : Group rows) : HandlerRecursion.Group ι :=
  fun i => compile (group i) .done

/-- Interpret the original clauses without splitting them, consuming one
unit of depth on function entry. Handler nesting consumes no call depth. -/
def unfoldGroup (group : Group rows) : Nat → Calls ι
  | 0 => fun _ _ => .cutoff
  | k+1 => fun i n => direct (unfoldGroup group k) n (group i)

section
variable (group : Group rows)

theorem lexical_unfolding (depth : Nat) :
    HandlerRecursion.source (lowerGroup group) depth = unfoldGroup group depth := by
  induction depth with
  | zero => rfl
  | succ k ih =>
    rw [HandlerRecursion.source, unfoldGroup, ih]
    exact funext fun i => funext fun n => lower_correct _ (group i) n

/-- Install the compiled recursive group under arbitrary suspended scopes,
including return contexts that have pending actions. -/
theorem in_context (depth : Nat) (i : ι) (stack : DeepHandlers.Stack out n) :
    DeepHandlers.run stack (execute n (HandlerRecursion.compile (lowerGroup group) depth i)) =
      DeepHandlers.run stack (unfoldGroup group depth i n) := by
  apply congrArg (fun t : Flow n n => DeepHandlers.run stack t)
  rw [HandlerRecursion.recursive_lowering, lexical_unfolding]

variable (i : ι) (host : Handler σ) (s : σ) (control : ContLinear.ControlObserver σ)

def sourceRun (depth : Nat) :=
  report host (unfoldGroup group depth i 0) s control

def targetRun := HandlerRecursion.compiled (lowerGroup group) i host s control

theorem agreement :
    targetRun group i host s control = sourceRun group i host s control := by
  funext depth
  unfold targetRun HandlerRecursion.compiled sourceRun
  rw [HandlerRecursion.recursive_lowering, lexical_unfolding]

/-- Completed success or failure at one depth fixes every deeper result.
A cutoff guarantees only the chronological prefix already observed. -/
theorem stable {a b : Nat} (le : a ≤ b) :
    Extends (sourceRun group i host s control a) (targetRun group i host s control b) := by
  unfold sourceRun targetRun
  rw [← lexical_unfolding]
  exact HandlerRecursion.stable _ _ _ _ _ le

theorem unique_result {a b : Nat}
    (src : (sourceRun group i host s control a).result ≠ none)
    (tgt : (targetRun group i host s control b).result ≠ none) :
    sourceRun group i host s control a = targetRun group i host s control b := by
  unfold sourceRun at src ⊢
  rw [← lexical_unfolding] at src ⊢
  exact HandlerRecursion.unique_result (lowerGroup group) i host s control src tgt

/-- Finite observations agree even when the computation never returns.
The exposed row includes failures and a one-shot bound holds on every
prefix, independently of the existence of a completed trace. -/
theorem observations (closed : Closed (rows i)) (es : List ContLinear.Event) :
    let src := Observed (sourceRun group i host s control) es
    let tgt := Observed (targetRun group i host s control) es
    (src ↔ tgt) ∧ (src ∨ tgt →
      (∀ e ∈ es, Permitted (rows i) e) ∧ ∀ id, ContLinear.resumes id es ≤ 1) := by
  rw [← agreement]
  refine ⟨Iff.rfl, fun h => ?_⟩
  exact HandlerRecursion.prefix_safe (lowerGroup group) i host s control
    (fun j => lower_admits (group j)) closed (.inr (Or.elim h id id))

theorem sound (closed : Closed (rows i)) (depth : Nat) :
    let target := execute 0 (HandlerRecursion.compile (lowerGroup group) depth i)
    let obs := targetRun group i host s control depth
    DeepHandlers.Resolved target ∧ DeepHandlers.Resolved (unfoldGroup group depth i 0) ∧
    obs = sourceRun group i host s control depth ∧
    (∀ e ∈ obs.events, Permitted (rows i) e) ∧ (∀ id, ContLinear.Usage id obs) := by
  unfold sourceRun
  rw [← lexical_unfolding]
  exact HandlerRecursion.checked_execution (lowerGroup group) i host s control
    (fun j => lower_admits (group j)) closed depth
end

/-- Programs without calls use the empty index. Their compiler does not
need a recursion budget. -/
abbrev Standalone := Term (fun _ : Empty => [])

def source (t : Standalone r) (n : Nat) : Flow n n := direct Empty.elim n t
def lower (t : Standalone r) : DeepHandlers.Code false :=
  HandlerRecursion.inlineCalls Empty.elim (compile t .done)

theorem standalone_correct (t : Standalone r) (n : Nat) : execute n (lower t) = source t n := by
  rw [DeepHandlers.lowering_correct]
  unfold source lower
  rw [HandlerRecursion.inline_correct (f := Empty.elim) (fun i => nomatch i)]
  exact lower_correct _ _ _

theorem standalone_admits (t : Standalone r) : DeepHandlers.Admits r (lower t) :=
  HandlerRecursion.inline_admits (g := Empty.elim) (fun i => nomatch i) (lower_admits t)

#print axioms compile_correct
#print axioms compile_admits
#print axioms in_context
#print axioms agreement
#print axioms observations
#print axioms unique_result
#print axioms sound
#print axioms standalone_correct
end Risp.HandlerComposition
