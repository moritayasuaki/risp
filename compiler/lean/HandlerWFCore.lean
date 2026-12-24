import HandlerRanking

/-!
Unbounded lexical and compiled execution for well-founded call groups.
A key can contain actual arguments and a closure environment. Calls in a
continuation can depend on the host's reply, even when no fixed natural
bound on the height of the whole interaction tree exists.
-/
namespace Risp.HandlerWF
open IOCompiler (Val)
open IOEffects (Handler)
open EffectHandlers (Row Closed Permitted)
open DeepHandlers (Flow Code Admits execute interpret report)
open HandlerComposition (Term Group direct lowerGroup)
open HandlerRecursion (Calls Total inlineCalls Refines)
open ContLinear (ControlObserver Usage)

variable {ι : Type} {rows : ι → Row} {lt : ι → ι → Prop}

/-- Every direct or indirect call, even inside a handler prefix or a
deferred suffix, is to a predecessor of the current invocation. -/
def Below (lt : ι → ι → Prop) (i : ι) : Term rows r → Prop
  | .ret _ | .fail _ | .ask .. | .perform .. => True
  | .call j => lt j i
  | .letIn a k => Below lt i a ∧ ∀ x, Below lt i (k x)
  | .scope _ body start _ finish =>
    Below lt i body ∧ (∀ key vs, Below lt i (start key vs)) ∧
    ∀ key vs env x, Below lt i (finish key vs env x)
  | .widen a _ => Below lt i a

def Descending (group : Group rows) (lt : ι → ι → Prop) :=
  ∀ i, Below lt i (group i)

/-- Restrict the call alphabet to actual predecessors. No sentinel or
default result is needed to supply the recursive environment. -/
private def restrict (i : ι) (t : Term rows r) (ok : Below lt i t) :
    Term (fun j : {j // lt j i} => rows j.val) r :=
  match t with
  | .ret x => .ret x
  | .fail e => .fail e
  | .ask q k site => .ask q k site
  | .perform site key args => .perform site key args
  | .call j => .call (rows := fun j : {j // lt j i} => rows j.val) ⟨j,ok⟩
  | .letIn a k => .letIn (restrict i a ok.1) (fun x => restrict i (k x) (ok.2 x))
  | .scope sel body start respond finish =>
    .scope sel (restrict i body ok.1)
      (fun key args => restrict i (start key args) (ok.2.1 key args)) respond
      (fun key args env v => restrict i (finish key args env v) (ok.2.2 key args env v))
  | .widen a sub => .widen (restrict i a ok) sub

private theorem restrict_direct (calls : Calls ι) (i : ι) (t : Term rows r)
    (ok : Below lt i t) (n : Nat) :
    direct (fun j => calls j.val) n (restrict i t ok) = direct calls n t := by
  induction t generalizing n with
  | ret | fail | ask | perform | call => rfl
  | letIn _ _ a k => simp only [restrict,direct,a,k]
  | scope _ _ _ _ _ b s f => simp only [restrict,direct,b,s,f]
  | widen _ _ h => exact h ok n

private theorem restrict_inline (calls : ι → Code false) (i : ι)
    (t : Term rows r) (ok : Below lt i t) (k : Val → HandlerRecursion.Term ι b)
    (k' : Val → HandlerRecursion.Term {j // lt j i} b)
    (same : ∀ v, inlineCalls (fun j => calls j.val) (k' v) = inlineCalls calls (k v)) :
    inlineCalls (fun j => calls j.val) (HandlerComposition.compile (restrict i t ok) k') =
    inlineCalls calls (HandlerComposition.compile t k) := by
  induction t generalizing b with
  | ret => exact same _
  | fail => rfl
  | ask | perform | call => simp only [restrict,HandlerComposition.compile,inlineCalls,same]
  | letIn a next ah kh =>
    exact ah ok.1 (fun v => HandlerComposition.compile (next v) k)
      (fun v => HandlerComposition.compile (restrict i (next v) (ok.2 v)) k')
      (fun v => kh v (ok.2 v) _ _ same)
  | scope _ _ _ _ _ body start finish =>
    simp only [restrict,HandlerComposition.compile,inlineCalls]
    rw [body ok.1 .done .done (fun _ => rfl)]
    congr 1
    · funext key args
      exact start key args (ok.2.1 key args) _ _ (fun _ => rfl)
    · funext key args reply v
      exact finish key args reply.saved v (ok.2.2 key args reply.saved v) _ _ (fun _ => rfl)
    · exact funext same
  | widen _ _ ih => exact ih ok k k' same

/- A tree can branch over all strings. Each *individual* execution
eventually stabilizes even if there is no depth at which the entire
tree stabilizes. The shift constructor skips one initial approximation.
It can be used independently in different reply branches. -/
open DeepHandlers (Answer Frame)
open IOEffects (Request Reply)

inductive Approaches : {d n : Nat} → Flow d n → (Nat → Flow d n) → Prop where
  | done {a : Answer} : Approaches (Flow.done (out := d) a) (fun _ => .done a)
  | failed {e : String} : Approaches (Flow.failed (out := d) (n := n) e) (fun _ => .failed e)
  | ask {q : Request} {f : Reply q → Flow d n} {g : Nat → Reply q → Flow d n} {site} :
      (∀ r, Approaches (f r) (fun k => g k r)) →
      Approaches (.ask q f site) (fun k => .ask q (g k) site)
  | request {a key args} {f : Val → Flow d n} {g : Nat → Val → Flow d n} :
      (∀ r, Approaches (f r) (fun k => g k r)) →
      Approaches (.request a key args f) (fun k => .request a key args (g k))
  | create {a} {t : Flow d (n+1)} {u : Nat → Flow d (n+1)} :
      Approaches t u → Approaches (.create a t) (fun k => .create a (u k))
  | transfer {a v} {t : Flow d n} {u : Nat → Flow d n} :
      Approaches t u → Approaches (.transfer a v t) (fun k => .transfer a v (u k))
  | shift {t : Flow d n} {u : Nat → Flow d n} :
      Approaches t (fun k => u (k+1)) → Approaches t u

private theorem Approaches.drop {x : Flow d n} {y : Nat → Flow d n} (h : Approaches x y) :
    Approaches x (fun k => y (k+1)) := by
  induction h with
  | done => exact .done
  | failed => exact .failed
  | ask _ ih => exact .ask ih
  | request _ ih => exact .request ih
  | create _ ih => exact .create ih
  | transfer _ ih => exact .transfer ih
  | shift h _ => exact h

theorem Approaches.bind {x : Flow m n} {y : Nat → Flow m n}
    {f : Answer → Flow d m} {g : Nat → Answer → Flow d m}
    (h : Approaches x y) (fg : ∀ a, Approaches (f a) (fun k => g k a)) :
    Approaches (DeepHandlers.bind x f) (fun k => DeepHandlers.bind (y k) (g k)) := by
  induction h generalizing g with
  | done => exact fg _
  | failed => exact .failed
  | ask _ ih => exact .ask fun r => ih r fg
  | request _ ih => exact .request fun r => ih r fg
  | create _ ih => exact .create (ih fg)
  | transfer _ ih => exact .transfer (ih fg)
  | shift _ ih => exact .shift (ih (fun a => (fg a).drop))

theorem Approaches.discharge {x : Flow d n} {y : Nat → Flow d n}
    {f : Frame d} {g : Nat → Frame d} (h : Approaches x y)
    (sel : ∀ k, (g k).selects = f.selects)
    (pre : ∀ key vs i, Approaches (f.pre key vs i) (fun k => (g k).pre key vs i))
    (post : ∀ key vs r a, Approaches (f.post key vs r a) (fun k => (g k).post key vs r a)) :
    Approaches (DeepHandlers.discharge f x) (fun k => DeepHandlers.discharge (g k) (y k)) := by
  induction h generalizing g with
  | done => exact .done
  | failed => exact .failed
  | ask _ ih => exact .ask fun r => ih r sel pre post
  | create _ ih => exact .create (ih sel pre post)
  | transfer _ ih => exact .transfer (ih sel pre post)
  | @request _ _ key args _ _ _ ih =>
    simp only [DeepHandlers.discharge,sel]
    split
    · exact .create ((pre key args _).bind fun r =>
        (ih r.value sel pre post).bind (post key args r))
    · exact .request fun r => ih r sel pre post
  | shift _ ih =>
    exact .shift (ih (g := fun k => g (k+1)) (fun k => sel (k+1))
      (fun key vs i => (pre key vs i).drop) (fun key vs r a => (post key vs r a).drop))

private theorem Approaches.eval {f : Calls ι} {g : Nat → Calls ι}
    (step : ∀ i n, Approaches (f i n) (fun k => g k i n))
    (t : HandlerRecursion.Term ι b) (n : Nat) :
    Approaches (HandlerRecursion.eval f n t) (fun k => HandlerRecursion.eval (g k) n t) := by
  induction t generalizing n with
  | done => exact .done
  | resume => exact .transfer .done
  | failed => exact .failed
  | ask _ _ _ ih => exact .ask fun r => ih r _
  | perform _ _ _ _ ih => exact .request fun r => ih r _
  | call j _ ih => exact (step j _).bind fun a => ih a.value _
  | handle _ _ _ _ _ pre post body next =>
    simp only [HandlerRecursion.eval]
    refine Approaches.bind (Approaches.discharge (body _) (fun _ => rfl) ?_ ?_)
      fun a => next a.value _
    · exact fun key args i => pre key args i
    · exact fun key args r a => post key args r a.value _

theorem Approaches.observe {x : Flow 0 n} {y : Nat → Flow 0 n} (h : Approaches x y)
    (host : Handler σ) (stack : List Nat) (next : Nat) (s : σ) (control : ControlObserver σ) :
    ∃ k, DeepHandlers.observe host (y k) stack next s control =
      DeepHandlers.observe host x stack next s control := by
  induction h generalizing stack next s with
  | done | failed | request => exact ⟨0,rfl⟩
  | @ask _ q f g site _ ih =>
    cases hr : host q s with
    | mk r s' =>
      cases r with
      | error e => exact ⟨0,by simp only [DeepHandlers.observe,hr]⟩
      | ok a =>
        obtain ⟨k,eq⟩ := ih a stack next s'
        exact ⟨k,by simp only [DeepHandlers.observe,hr,eq]⟩
  | create _ ih =>
    obtain ⟨k,eq⟩ := ih (next :: stack) (next+1) (control (.create next) s)
    exact ⟨k,by simp only [DeepHandlers.observe,eq]⟩
  | transfer _ ih =>
    cases stack with
    | nil => exact ⟨0,rfl⟩
    | cons token tail =>
      obtain ⟨k,eq⟩ := ih tail next (control (.resume token) s)
      exact ⟨k,by simp only [DeepHandlers.observe,eq]⟩
  | shift _ ih =>
    obtain ⟨k,eq⟩ := ih stack next s
    exact ⟨k+1,eq⟩

section
variable (wf : WellFounded lt) (group : Group rows) (ok : Descending group lt)

/-- Interpret the original lexical clauses by well-founded descent. -/
def source : Calls ι :=
  wf.fix (C := fun _ => (n : Nat) → Flow n n) fun i recCall n =>
    direct (fun j => recCall j.val j.property) n (restrict i (group i) (ok i))

/-- Compile each invocation in the environment of compiled predecessors.
This yields the usual deep-handler code with explicit frames. -/
def compile : ι → Code false :=
  wf.fix (C := fun _ => Code false) fun i recCall =>
    inlineCalls (fun j => recCall j.val j.property)
      (HandlerComposition.compile (restrict i (group i) (ok i)) .done)

theorem source_unfold (i : ι) (n : Nat) :
    source wf group ok i n = direct (source wf group ok) n (group i) := by
  conv => lhs; unfold source; rw [WellFounded.fix_eq]
  exact restrict_direct (source wf group ok) i (group i) (ok i) n

theorem compile_unfold (i : ι) :
    compile wf group ok i = inlineCalls (compile wf group ok) (lowerGroup group i) := by
  conv => lhs; unfold compile; rw [WellFounded.fix_eq]
  exact restrict_inline (compile wf group ok) i (group i) (ok i) .done .done (fun _ => rfl)

/-- A well-founded source tree is the limit of the usual approximations:
every finite unfolding is a refinement prefix of this exact tree. -/
theorem refines (depth : Nat) (i : ι) (n : Nat) :
    Refines (HandlerComposition.unfoldGroup group depth i n) (source wf group ok i n) := by
  induction depth generalizing i n with
  | zero => exact .cutoff
  | succ d ih =>
    rw [source_unfold]
    have h := HandlerRecursion.eval_mono ih
      (HandlerComposition.compile (group i) .done) n
    simp only [HandlerComposition.lower_correct] at h
    exact h

theorem agreement (i : ι) (n : Nat) :
    execute n (compile wf group ok i) = source wf group ok i n := by
  rw [DeepHandlers.lowering_correct]
  induction i using wf.induction generalizing n with
  | h i ih =>
    conv => lhs; unfold compile; rw [WellFounded.fix_eq]
    conv => rhs; unfold source; rw [WellFounded.fix_eq]
    let sub : Calls {j // lt j i} := fun j => source wf group ok j.val
    let code : {j // lt j i} → Code false := fun j => compile wf group ok j.val
    have step : ∀ j m, interpret m (code j) = sub j m :=
      fun j m => ih _ j.property m
    exact (HandlerRecursion.inline_correct step
      (HandlerComposition.compile (restrict i (group i) (ok i)) .done) n).trans
      (HandlerComposition.lower_correct sub _ n)

theorem Approaches.total {x : Flow d n} {y : Nat → Flow d n} (h : Approaches x y) :
    Total x := by
  induction h with
  | done | failed => trivial
  | ask _ ih | request _ ih | create _ ih | transfer _ ih | shift _ ih => exact ih

/-- All calls in the restricted term are justified by well-founded
induction. Consuming one unfolding at function entry corresponds to
skipping the first approximation of the recursive group. -/
private theorem approaches (i : ι) (n : Nat) :
    Approaches (source wf group ok i n)
      (fun k => HandlerComposition.unfoldGroup group k i n) := by
  induction i using wf.induction generalizing n with
  | h i ih =>
    let sub : Calls {j // lt j i} := fun j => source wf group ok j.val
    let approx : Nat → Calls {j // lt j i} :=
      fun k j => HandlerComposition.unfoldGroup group k j.val
    have h := Approaches.eval (f := sub) (g := approx) (fun j m => ih _ j.property m)
      (HandlerComposition.compile (restrict i (group i) (ok i)) .done) n
    simp only [HandlerComposition.lower_correct,sub,approx,restrict_direct] at h
    rw [source_unfold]
    exact .shift h

theorem total (i : ι) (n : Nat) : Total (source wf group ok i n) :=
  (approaches wf group ok i n).total

theorem admitted (i : ι) : Admits (rows i) (compile wf group ok i) := by
  induction i using wf.induction with
  | h i ih =>
    unfold compile
    rw [WellFounded.fix_eq]
    exact HandlerRecursion.inline_admits
      (g := fun j : {j // lt j i} => compile wf group ok j.val)
      (fun j => ih _ j.property) (HandlerComposition.lower_admits (restrict i (group i) (ok i)))

/-- Neither execution needs a depth argument or a node count. The two
reports contain identical requests, replies, resumption IDs and values,
final states and results, including host failures. -/
theorem all_inputs (i : ι) (closed : Closed (rows i))
    (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    let r := report host (source wf group ok i 0) s control
    let t := report host (execute 0 (compile wf group ok i)) s control
    r.result ≠ none ∧ t.result ≠ none ∧ r = t ∧
      (∀ id, Usage id t) ∧ (∀ e ∈ t.events, Permitted (rows i) e) := by
  obtain ⟨_,_,_,row,linear⟩ := DeepHandlers.handled_execution _ _
    (admitted wf group ok i) closed host s control
  have done := (total wf group ok i 0).observe host [] 0 s control
  have eq := agreement wf group ok i 0
  intro r t
  have same : t = r := congrArg (fun tree => report host tree s control) eq
  exact ⟨done, same.symm ▸ done, same.symm, linear, row⟩

/-- Even for an input-dependent recursion height, a completed preview is
the complete well-founded execution for that concrete host. -/
theorem preview (i : ι) (host : Handler σ) (s : σ) (control : ControlObserver σ)
    (depth : Nat) :
    HandlerRecursion.Extends (HandlerComposition.sourceRun group i host s control depth)
      (report host (execute 0 (compile wf group ok i)) s control) := by
  rw [agreement]
  exact (refines wf group ok depth i 0).observe host [] 0 s control

/-- For any fixed host and input the original approximation semantics
eventually produces the full well-founded reports. The threshold may
depend on the input, and no bound is required to use `all_inputs`. -/
theorem convergence (i : ι) (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    ∃ k, ∀ d ≥ k,
      HandlerComposition.sourceRun group i host s control d =
        report host (source wf group ok i 0) s control ∧
      HandlerComposition.targetRun group i host s control d =
        report host (execute 0 (compile wf group ok i)) s control := by
  obtain ⟨k,eq⟩ := (approaches wf group ok i 0).observe host [] 0 s control
  have finished := (total wf group ok i 0).observe host [] 0 s control
  rw [← eq] at finished
  refine ⟨k,fun d le => ?_⟩
  have stable := (HandlerComposition.stable group i host s control le).2 finished
  rw [HandlerComposition.agreement] at stable
  rw [HandlerComposition.agreement,agreement,← stable]
  exact ⟨eq,eq⟩
end

private theorem rank_below (rank : ι → Nat) (i : ι) (t : Term rows r)
    (h : HandlerComposition.Smaller rank (rank i) t) :
    Below (fun j k => rank j < rank k) i t := by
  induction t with
  | ret | fail | ask | perform | call => exact h
  | letIn _ _ a k => exact ⟨a h.1, fun v => k v (h.2 v)⟩
  | scope _ _ _ _ _ b s f =>
    exact ⟨b h.1, (fun k vs => s k vs (h.2.1 k vs)),
      fun k vs env x => f k vs env x (h.2.2 k vs env x)⟩
  | widen _ _ ih => exact ih h

theorem of_ranked {group : Group rows} {rank : ι → Nat}
    (h : HandlerComposition.Ranked group rank) :
    Descending group (fun j i => rank j < rank i) :=
  fun i => rank_below rank i _ (h i).2

#print axioms agreement
#print axioms convergence
#print axioms all_inputs
end Risp.HandlerWF
