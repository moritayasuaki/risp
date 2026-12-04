import IOCompiler

/-! Removing the call-depth index from terminating runs and finite trace observations.
A cutoff records the part of the execution reached so far. It is distinct from an
actual host error, even when that error has the same message as a resource limit. -/
namespace Risp.IOCompiler.Observation
open IOEffects

/-- A deeper unfolding can extend a cutoff; all earlier observable decisions
(requests, locations, returned values and errors) remain fixed. -/
inductive Extends : Tree α → Tree α → Prop where
  | cutoff (t) : Extends .cutoff t
  | done (v) : Extends (.done v) (.done v)
  | failed (e) : Extends (.failed e) (.failed e)
  | ask (q k k' site) (next : ∀ r, Extends (k r) (k' r)) :
      Extends (.ask q k site) (.ask q k' site)

theorem Extends.refl (t : Tree α) : Extends t t := by
  induction t with
  | done v => exact .done v
  | failed e => exact .failed e
  | cutoff => exact .cutoff _
  | ask q k site ih => exact .ask _ _ _ _ ih

theorem Extends.trans {s t u : Tree α} (h : Extends s t) (h' : Extends t u) : Extends s u := by
  induction h generalizing u with
  | cutoff => exact .cutoff _
  | done | failed => exact h'
  | ask q k k' site next ih =>
    cases h' with
    | ask _ _ _ _ later => exact .ask _ _ _ _ (fun r => ih r (later r))

theorem Extends.bind {s t : Tree α} {f g : α → Tree β} (h : Extends s t)
    (next : ∀ x, Extends (f x) (g x)) : Extends (s.bind f) (t.bind g) := by
  induction h with
  | cutoff => exact .cutoff _
  | done v => exact next v
  | failed e => exact .failed e
  | ask q k k' site h ih => exact .ask _ _ _ _ ih

abbrev DispatchExtends (d d' : Dispatch) := ∀ n vs, Extends (d n vs) (d' n vs)

private theorem apply_extends {d d' : Dispatch} (h : DispatchExtends d d') (v : Val) (vs : List Val) :
    Extends (applyFn d v vs) (applyFn d' v vs) := by
  induction v generalizing vs with
  | fnVal name => exact h name vs
  | closed f x ih _ => exact ih (x::vs)
  | _ => exact .failed _

mutual
theorem eval_extends {d d' : Dispatch} (h : DispatchExtends d d') (e : Expr) (env : Env) :
    Extends (evalExpr d env e) (evalExpr d' env e) := by
  cases e with
  | lit v => exact .done v
  | fnVal name _ => exact .done (Val.fnVal name)
  | place i path => exact .refl _
  | block e => exact eval_extends h e env
  | pair a b => exact (eval_extends h a env).bind fun _ => (eval_extends h b env).bind fun _ => .refl _
  | branch c y n =>
    apply (eval_extends h c env).bind
    intro v
    cases v with
    | boolean b => cases b <;> first | exact eval_extends h y env | exact eval_extends h n env
    | _ => exact .refl _
  | bind i ty a b => exact (eval_extends h a env).bind fun v => eval_extends h b ((i,v)::env)
  | dropThen a b => exact (eval_extends h a env).bind fun _ => eval_extends h b env
  | scalar _ as | host _ _ as => exact (args_extends h as env).bind fun _ => .refl _
  | call n as => exact (args_extends h as env).bind (h n)
  | close n ty as => exact (args_extends h as env).bind fun _ => .refl _
  | invoke callee as =>
    apply (eval_extends h callee env).bind
    intro f
    apply (args_extends h as env).bind
    exact apply_extends h f
theorem args_extends {d d' : Dispatch} (h : DispatchExtends d d') (as : Args) (env : Env) :
    Extends (evalArgs d env as) (evalArgs d' env as) := by
  cases as with
  | nil => exact .done []
  | cons a as => exact (eval_extends h a env).bind fun _ => (args_extends h as env).bind fun _ => .refl _
end

theorem source_step (p : Program) (depth : Nat) : DispatchExtends (source p depth) (source p (depth+1)) := by
  induction depth with
  | zero => exact fun _ _ => .cutoff _
  | succ n ih =>
    intro name vs
    cases hd : p name with
    | none => simp [source, hd, Extends.failed]
    | some d =>
      simp only [source, hd]
      split
      · exact eval_extends ih d.body _
      · exact .refl _

theorem source_extends (p : Program) {n m : Nat} (h : n ≤ m) :
    DispatchExtends (source p n) (source p m) := by
  induction h with
  | refl => exact fun _ _ => .refl _
  | step _ ih => exact fun name vs => (ih name vs).trans (source_step p _ name vs)

/-- Both channels, file operations, polls, and stdin reads stay in a single
ordered transcript, including failed operations and the replies that led to
subsequent control flow. -/
structure Event where
  request : Request
  location : Option Nat
  reply : Except String (Reply request)

structure Report (α σ : Type) where
  events : List Event
  result : Option (Except String α)
  state : σ

def observe (h : Handler σ) (tree : Tree α) (s : σ) : Report α σ :=
  match tree with
  | .done a => ⟨[], some (.ok a), s⟩
  | .failed reason => ⟨[], some (.error reason), s⟩
  | .cutoff => ⟨[], none, s⟩
  | .ask q k site =>
    let (answer, s') := h q s
    let event := Event.mk q site answer
    match answer with
    | .ok r =>
      let tail := observe h (k r) s'
      { tail with events := event :: tail.events }
    | .error reason => ⟨[event], some (.error (locatedError q site reason)), s'⟩

/-- The executable `run` erases the distinction between a cutoff and its
legacy diagnostic. Successful values, genuine failures, and state are unchanged. -/
theorem observe_run (h : Handler σ) (t : Tree α) (s : σ) :
    run h t s = ((observe h t s).result.getD (.error "call depth limit"), (observe h t s).state) := by
  induction t generalizing s with
  | done | failed | cutoff => rfl
  | ask q k site ih =>
    cases he : h q s with
    | mk answer s' => cases answer <;> simp [observe, run, he, ih]

theorem Extends.events_prefix {a b : Tree α} (h : Extends a b) (host : Handler σ) (s : σ) :
    (observe host a s).events.IsPrefix (observe host b s).events := by
  induction h generalizing s with
  | done | failed => exact ⟨[], by simp⟩
  | cutoff => exact List.nil_prefix
  | ask q k k' site next ih =>
    cases he : host q s with
    | mk answer s' =>
      cases answer with
      | error reason => simp [observe, he]
      | ok r => simpa [observe, he] using ih r s'

theorem Extends.completed {a b : Tree α} (h : Extends a b) (host : Handler σ) (s : σ)
    (finished : (observe host a s).result ≠ none) : observe host b s = observe host a s := by
  induction h generalizing s with
  | done | failed => rfl
  | cutoff => contradiction
  | ask q k k' site next ih =>
    cases he : host q s with
    | mk answer s' =>
      cases answer with
      | error reason => simp [observe, he]
      | ok r =>
        simp [observe, he] at finished ⊢
        simp [ih r s' finished]

/-- A terminating or genuinely failing run has a final transcript and final host
state, independent of all larger choices of recursion budget. -/
theorem completed_stable (p : Program) {n m : Nat} (more : n ≤ m) (name : String) (args : List Val)
    (h : Handler σ) (s : σ) (finished : (observe h (source p n name args) s).result ≠ none) :
    observe h (native (compileProgram p) m name args) s = observe h (source p n name args) s := by
  rw [native_eq_source]
  exact (source_extends p more name args).completed h s finished

/-- A finite observation of a potentially infinite computation is a finite
prefix of the transcript of some finite unfolding. -/
def HasPrefix (engine : Nat → Tree α) (h : Handler σ) (s : σ) (events : List Event) : Prop :=
  ∃ n, events.IsPrefix (observe h (engine n) s).events

def Completes (engine : Nat → Tree α) (h : Handler σ) (s : σ) (report : Report α σ) : Prop :=
  report.result ≠ none ∧ ∃ n, observe h (engine n) s = report

theorem all_prefixes_equiv (p : Program) (name : String) (args : List Val) (h : Handler σ) (s : σ)
    (events : List Event) :
    HasPrefix (fun n => native (compileProgram p) n name args) h s events ↔
    HasPrefix (fun n => source p n name args) h s events := by
  simp only [native_eq_source]

theorem completes_equiv (p : Program) (name : String) (args : List Val) (h : Handler σ) (s : σ)
    (report : Report Val σ) :
    Completes (fun n => native (compileProgram p) n name args) h s report ↔
    Completes (fun n => source p n name args) h s report := by
  simp only [native_eq_source]

/-- The finite observations of one execution are consistent as the budget grows. -/
theorem prefixes_stable (p : Program) {n m : Nat} (more : n ≤ m) (name : String) (args : List Val)
    (h : Handler σ) (s : σ) :
    (observe h (source p n name args) s).events.IsPrefix
      (observe h (native (compileProgram p) m name args) s).events := by
  rw [native_eq_source]
  exact (source_extends p more name args).events_prefix h s

end Risp.IOCompiler.Observation
