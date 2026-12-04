import MachinePrefixes

/-! The control frames of the ordinary evaluator. The source typing derivation supplies
    the type expected by each suspended frame and the type of its continuation. -/
namespace Risp.Machine.Control
open Risp.Core (Ty Env Bounds Term Slot Module node)
open Risp.CallMachine (Value)
open Risp.OwnedStore (Cell pack Shaped)
open Risp.Machine.Prefix (WellFormed PinnedStep pins)

/-- A possibly partially moved owner keeps its instantiated shape. Merely retaining
    a handle binding does not imply a live loan or give permission to read it. -/
def Holds (m : Module) (s : State) (ctx : Context) (env : Env) : Prop :=
  ∀ id kind, env.lookup id = some kind → match kind with
    | .owner ty _ => ∃ r cell, ctx.locals.lookup id = some (.owner r) ∧ s.store.lookup r = some cell
        ∧ Shaped m.program.globals cell (ty.subst ctx.substitution)
    | .handle _ unique => ∃ a, ctx.locals.lookup id = some (.handle a unique) ∧ a.root < s.nextRoot

inductive Form where
  | branch (guard yes no : Term) (result : Ty)
  | sequence (effect body : Term) (result : Ty)
  | bind (id : Nat) (mutable : Bool) (ty : Ty) (init body : Term) (result : Ty)

def Form.term : Form → Term
  | .branch g l r t => node (.branch t) (.value t) [g,l,r]
  | .sequence e b t => node (.sequence t) (.value t) [e,b]
  | .bind id writable ty init body t => node (.bind id writable ty t) (.value t) [init,body]

def Form.result : Form → Ty
  | .branch _ _ _ t | .sequence _ _ t | .bind _ _ _ _ _ t => t

def Form.first : Form → Term
  | .branch g .. | .sequence g .. | .bind _ _ _ g .. => g

def Form.input : Form → Ty
  | .branch .. => .bool
  | .sequence .. => .unit
  | .bind _ _ ty .. => ty

/-- Defunctionalized continuations in source order. -/
def Form.frame (form : Form) (ctx : Context) (roots : List Nat) : List Task :=
  match form with
  | .branch _ l r _ => [.choose ctx l r]
  | .sequence _ b _ => [.discardUnit,.spine ctx b roots]
  | .bind i _ _ _ b _ => [.bindLocal ctx i b roots]

def Form.start (form : Form) (ctx : Context) (roots : List Nat) : Task :=
  match form with
  | .branch .. => .eval ctx form.term
  | .sequence .. | .bind .. => .spine ctx form.term roots

def Form.firstTask (form : Form) (ctx : Context) : Task :=
  match form with
  | .bind .. => .charge (.bindInit ctx form.first)
  | _ => .charge (.eval ctx form.first)

def Branches (m : Module) (bs : Bounds) (env : Env) (form : Form) : Prop :=
  match form with
  | .branch _ l r t => Risp.Core.Typed m.program bs env l (.value t) ∧ Risp.Core.Typed m.program bs env r (.value t)
  | .sequence _ b t => Risp.Core.Typed m.program bs env b (.value t)
  | .bind i writable a _ b t => Risp.Core.Typed m.program bs ((i,.owner a writable)::env) b (.value t)

theorem split_typing (form : Form) (source : Risp.Core.Typed m.program bs env form.term (.value form.result)) :
    Risp.Core.Typed m.program bs env form.first (.value form.input) ∧ Branches m bs env form := by
  cases form <;> cases source with
    | node _ _ rule kids =>
      cases rule
      cases kids with | cons first rest =>
        cases rest with | cons second rest =>
          first | exact ⟨first,second⟩ | cases rest with | cons third _ => exact ⟨first,second,third⟩

private theorem first_step (form : Form) (atForm : s.work = form.start ctx roots :: tail) :
    transition m s = .ok {s with work := form.firstTask ctx :: form.frame ctx roots ++ tail} := by
  obtain ⟨slots,n,k,a,ret,ops,tasks⟩ := s
  dsimp at atForm
  subst tasks
  cases form <;> rfl

private theorem split_well (form : Form) (wf : WellFormed s) (atForm : s.work = form.start ctx roots :: tail) :
    WellFormed {s with work := form.firstTask ctx :: form.frame ctx roots ++ tail} := by
  refine ⟨?_,wf.2.1,wf.2.2⟩
  intro token
  have initial := wf.1 token
  rw [currentAccount,atForm] at initial
  cases form <;> exact initial

theorem begin_control (form : Form) (wf : WellFormed s) (atForm : s.work = form.start ctx roots :: tail)
    (typed : Risp.Core.Typed m.program bs env form.term (.value form.result)) :
    ∃ u, transition m s = .ok u ∧ WellFormed u ∧ PinnedStep s u ∧ u.store = s.store ∧
      u.operands = s.operands ∧ u.work = form.firstTask ctx :: form.frame ctx roots ++ tail ∧
      Risp.Core.Typed m.program bs env form.first (.value form.input) ∧ Branches m bs env form :=
  ⟨_,first_step form atForm,split_well form wf atForm,fun _ _ => rfl,rfl,rfl,rfl,split_typing form typed⟩

private theorem root_mem (lookup : (storage : List (Nat × Cell)).lookup r = some c) : r ∈ storage.map Prod.fst := by
  have found := List.lookup_isSome_iff.mp (show (storage.lookup r).isSome from by rw [lookup]; rfl)
  obtain ⟨p,hp,e⟩ := found
  exact List.mem_map.mpr ⟨p,hp,(beq_iff_eq.mp e).symm⟩

private theorem old_observation (roots : RootsOK s) (isPin : (observed s.store a).isSome)
    (value : Value) : observed ((s.nextRoot,pack value)::s.store) a = observed s.store a := by
  cases key : s.store.lookup a.root with
  | none => simp [observed,key] at isPin
  | some c =>
    have earlier := roots.2 a.root (root_mem key)
    have diff : (a.root == s.nextRoot) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [observed,List.lookup_cons,diff]

private def extend (ctx : Context) (id r : Nat) := {ctx with locals := (id,.owner r)::ctx.locals}

private def bound (s : State) (ctx : Context) (id : Nat) (v : Value) (vs : List Operand)
    (body : Term) (roots : List Nat) (rest : List Task) : State :=
  {s with
    store := (s.nextRoot,pack v)::s.store
    nextRoot := s.nextRoot+1
    operands := vs
    work := .spine (extend ctx id s.nextRoot) body (s.nextRoot::roots) :: rest}

private theorem extended_env {id : Nat} (rootOK : RootsOK s) (h : Holds m s ctx env)
    (vt : Risp.CallMachine.Typed m.program.globals v (ty.subst ctx.substitution)) :
    Holds m (bound s ctx id v vs body roots rest) (extend ctx id s.nextRoot) ((id,.owner ty writable)::env) := by
  intro j kind found
  by_cases same : j = id
  · subst j
    simp only [List.lookup_cons_self,Option.some.injEq] at found
    subst kind
    exact ⟨s.nextRoot,pack v,by simp [extend],by simp [bound],Risp.OwnedStore.pack_shaped vt⟩
  · have different := beq_eq_false_iff_ne.mpr same
    simp only [List.lookup_cons,different] at found
    have old := h j kind found
    cases kind with
    | owner t writable =>
      obtain ⟨r,c,loc,key,shape⟩ := old
      have earlier := rootOK.2 r (root_mem key)
      have diff : (r == s.nextRoot) = false := beq_eq_false_iff_ne.mpr (by omega)
      exact ⟨r,c,by simpa [extend,List.lookup_cons,different] using loc,
         by simpa [bound,List.lookup_cons,diff] using key,shape⟩
    | handle t unique =>
      obtain ⟨a,loc,prior⟩ := old
      exact ⟨a,by simpa [extend,List.lookup_cons,different] using loc,Nat.lt_succ_of_lt prior⟩

/-- The next active source subexpression can be in ordinary evaluation mode or
    in block-spine mode, which remembers the locals due to leave that scope. -/
inductive Active (ctx : Context) (body : Term) : Task → Prop where
  | eval : Active ctx body (.charge (.eval ctx body))
  | spine (roots : List Nat) : Active ctx body (.spine ctx body roots)

def Resumes (m : Module) (bs : Bounds) (result : Ty) (vs : List Operand) (tail : List Task) (s : State) : Prop :=
  s.operands = vs ∧ ∃ ctx env body task, Active ctx body task ∧ s.work = task :: tail ∧
    Holds m s ctx env ∧ Risp.Core.Typed m.program bs env body (.value result)

private theorem scalar_resume {v : Value} {frames tasks : List Task} (wf : WellFormed s)
    (ops : s.operands = .value v :: vs) (work : s.work = frames ++ tail)
    (noOld : frames.flatMap deferred = []) (noNext : tasks.flatMap deferred = [])
    (empty : ∀ t, Risp.Cleanup.count t (Risp.OwnedStore.valueTree v) = 0) :
    WellFormed {s with operands := vs,work := tasks ++ tail} := by
  refine ⟨?_,wf.2.1,?_⟩
  · intro token
    have old := wf.1 token
    simpa [currentAccount,ops,work,List.flatMap_append,noOld,noNext,payload,Risp.Cleanup.forest,empty] using old
  · intro a member
    exact wf.2.2 a (by simpa [pins,ops] using member)

private theorem bound_wf {id : Nat} (wf : WellFormed s) (ops : s.operands = .value v :: vs)
    (work : s.work = .bindLocal ctx id body roots :: tail) :
    WellFormed (bound s ctx id v vs body roots tail) ∧ PinnedStep s (bound s ctx id v vs body roots tail) := by
  have keep : PinnedStep s (bound s ctx id v vs body roots tail) := fun a h => (old_observation wf.2.1 (wf.2.2 a h) v).symm
  refine ⟨⟨?_,?_,?_⟩,keep⟩
  · intro token
    have start := wf.1 token
    simp only [currentAccount,ops,work,bound,List.map_cons,List.flatMap_cons,deferred,List.nil_append,
      Risp.Cleanup.forest,payload,Risp.OwnedStore.pack_tokens] at start ⊢
    by_cases allocated : token < s.nextToken <;> simp only [allocated,if_true,if_false] at start ⊢ <;> omega
  · have roots := wf.2.1
    constructor
    · simp only [bound,List.map_cons,List.nodup_cons]
      exact ⟨fun mem => (Nat.lt_irrefl _ (roots.2 _ mem)),roots.1⟩
    · intro r member
      simp only [bound,List.map_cons,List.mem_cons] at member
      change r < s.nextRoot+1
      rcases member with rfl | old
      · omega
      · exact Nat.lt_succ_of_lt (roots.2 r old)
  · intro a mem
    have prior : a ∈ pins s := by simpa [pins,ops,bound] using mem
    rw [← keep a prior]
    exact wf.2.2 a prior

/-- The type inferred for a completed child supplies precisely the owned operand
    required by its waiting continuation. Local initialization transfers the
    value into a fresh packed root and extends the static/runtime environments
    in lockstep. All three alternatives preserve pending shared arguments. -/
theorem resume_control (form : Form) (branches : Branches m bs env form)
    (wf : WellFormed s) (locals : Holds m s ctx env)
    (typed : Risp.CallMachine.Typed m.program.globals v (form.input.subst ctx.substitution))
    (ops : s.operands = .value v :: vs) (work : s.work = form.frame ctx roots ++ tail) :
    ∃ u, transition m s = .ok u ∧ WellFormed u ∧ PinnedStep s u ∧ Resumes m bs form.result vs tail u := by
  cases form with
  | branch g l r t =>
    cases typed with | @boolean b =>
      let chosen := if b then l else r
      let task := Task.charge (.eval ctx chosen)
      let u : State := {s with work := task :: tail, operands := vs}
      have step : transition m s = .ok u := by
        obtain ⟨slots,n,k,a,ret,op,w⟩ := s
        dsimp at ops work; subst op; subst w; rfl
      have selected : Risp.Core.Typed m.program bs env chosen (.value t) := by
        cases b <;> first | exact branches.1 | exact branches.2
      exact ⟨u,step,scalar_resume (tasks := [task]) wf ops work rfl rfl (fun _ => rfl),fun _ _ => rfl,
        rfl,ctx,env,chosen,task,.eval,rfl,locals,selected⟩
  | sequence stmt body t =>
    cases typed
    let task := Task.spine ctx body roots
    let u : State := {s with work := task :: tail,operands := vs}
    have step : transition m s = .ok u := by
      obtain ⟨slots,n,k,a,ret,op,w⟩ := s
      dsimp at ops work; subst op; subst w; rfl
    exact ⟨u,step,scalar_resume (tasks := [task]) wf ops work rfl rfl (fun _ => rfl),fun _ _ => rfl,
      rfl,ctx,env,body,task,.spine roots,rfl,locals,branches⟩
  | bind id writable ty init body t =>
    have atBind : s.work = .bindLocal ctx id body roots :: tail := work
    have step : transition m s = .ok (bound s ctx id v vs body roots tail) := by
      obtain ⟨slots,n,k,a,ret,op,w⟩ := s
      dsimp at ops atBind; subst op; subst w; rfl
    obtain ⟨safe,pinned⟩ := bound_wf wf ops atBind
    exact ⟨_,step,safe,pinned,rfl,extend ctx id s.nextRoot,(id,.owner ty writable)::env,body,_,.spine _,rfl,
      extended_env wf.2.1 locals typed,branches⟩

/-- A path is a list of child indices into the exact resolved syntax of a function body.
    The local executable rule reconstructs the environment at each selected child. -/
structure Site where
  env : Env
  term : Term
  type : Risp.Core.OperandType

def locate (P : Risp.Core.Program) (bs : Bounds) : List Nat → Env → Term → Option Site
  | [],env,.node op annotation kids => some ⟨env,.node op annotation kids,annotation⟩
  | i::p,env,.node op _ kids => do
    let rule ← Risp.Core.contract P bs env op
    let child ← (termsOf kids)[i]?
    let (scope,_) ← rule.req[i]?
    locate P bs p scope child

private theorem child_at (deriv : Risp.Core.Children P bs kids requests) (i : Nat)
    (child : (termsOf kids)[i]? = some term) (req : requests[i]? = some (scope,ty)) :
    Risp.Core.Typed P bs scope term ty := by
  induction i generalizing kids requests with
  | zero =>
    cases deriv with
    | nil => contradiction
    | cons first _ => cases child; cases req; exact first
  | succ i ih =>
    cases deriv with
    | nil => contradiction
    | cons _ rest => exact ih rest child req

theorem located_typing (deriv : Risp.Core.Typed P bs env e ty) (path : List Nat)
    (found : locate P bs path env e = some atSite) : Risp.Core.Typed P bs atSite.env atSite.term atSite.type := by
  induction path generalizing env e ty with
  | nil =>
    cases deriv with | node sc ann rule kids => cases found; exact .node sc ann rule kids
  | cons i path ih =>
    cases deriv with | @node env op requests result forest scope ann rule kids =>
      obtain ⟨c,get,cs,_⟩ := Risp.Core.contract_complete rule
      simp only [locate,get,cs,bind,Option.bind] at found
      cases ch : (termsOf forest)[i]? with
      | none => simp [ch] at found
      | some t =>
        cases rq : requests[i]? with
        | none => simp [ch,rq] at found
        | some req =>
          obtain ⟨localEnv,localTy⟩ := req
          exact ih (child_at kids i ch rq) (by simpa [ch,rq] using found)

/-- A checked whole module supplies the waiting frame and first-child judgments
    at every control occurrence, including occurrences nested beneath lexical binders. -/
theorem prepared_control (cert : Risp.Core.Graph.CheckedModule) (d : Risp.Core.Definition)
    (declared : d ∈ cert.source.image.defs) (form : Form) (path : List Nat)
    (hit : locate cert.source.image.program d.sig.vars path (Risp.Core.formals d.sig.params) d.body =
      some ⟨env,form.term,.value form.result⟩) :
    Risp.Core.Typed cert.source.image.program d.sig.vars env form.first (.value form.input) ∧
      Branches cert.source.image d.sig.vars env form := by
  have entire := Risp.Core.validated_module _ cert.source.valid d declared
  exact split_typing form (located_typing entire path hit)

/-- These routing tasks only rearrange work. None may bring a hidden cleanup queue
    into the live token inventory. A non-binding block tail schedules its scope exit. -/
def simpleTail : Risp.Core.Op → Bool
  | .bind .. | .borrow .. | .sequence .. => false
  | _ => true

inductive Routing : Task → List Task → Prop where
  | charge (task : Task) (clear : deferred task = []) : Routing (.charge task) [task]
  | initializer : Routing (.bindInit ctx e) [.charge (.eval ctx e)]
  | block : Routing (.eval ctx (node (.block t) (.value t) [b])) [.spine ctx b []]
  | localBinding : Routing (.eval ctx (Form.bind i w a e b t).term) [.spine ctx (Form.bind i w a e b t).term []]
  | sequence : Routing (.eval ctx (Form.sequence e b t).term) [.spine ctx (Form.sequence e b t).term []]
  | tail (simple : simpleTail op = true) : Routing (.spine ctx (.node op annotation kids) roots)
        [.charge (.eval ctx (.node op annotation kids)),.leave roots]

theorem route_control (route : Routing first following) (atTask : s.work = first :: rest)
    (wf : WellFormed s) :
    transition m s = .ok {s with work := following ++ rest} ∧
      WellFormed {s with work := following ++ rest} ∧ PinnedStep s {s with work := following ++ rest} := by
  have unchanged : deferred first = following.flatMap deferred := by
    cases route with
    | charge task clear => simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,clear]; rfl
    | _ => rfl
  refine ⟨?_,⟨?_,wf.2.1,wf.2.2⟩,fun _ _ => rfl⟩
  · obtain ⟨slots,n,k,a,ret,ops,tasks⟩ := s
    dsimp at atTask; subst tasks
    cases route with
    | tail simple => cases ‹Risp.Core.Op› <;> first | contradiction | rfl
    | _ => rfl
  · intro token
    have h := wf.1 token
    simpa only [currentAccount,atTask,List.flatMap_cons,List.flatMap_append,unchanged] using h

/-- Resumption at a checked program occurrence uses the source rule for this
    particular continuation. The only dynamic typing premise is the value just
    produced by its child. No subsequent successful transition is assumed. -/
theorem prepared_resume (cert : Risp.Core.Graph.CheckedModule) (d : Risp.Core.Definition)
    (declared : d ∈ cert.source.image.defs) (form : Form) (path : List Nat)
    (hit : locate cert.source.image.program d.sig.vars path (Risp.Core.formals d.sig.params) d.body =
      some ⟨env,form.term,.value form.result⟩)
    (wf : WellFormed s) (envOK : Holds cert.source.image s ctx env)
    (valueOK : Risp.CallMachine.Typed cert.source.image.program.globals v (form.input.subst ctx.substitution))
    (ops : s.operands = .value v :: vs) (work : s.work = form.frame ctx roots ++ rest) :
    ∃ u, transition cert.source.image s = .ok u ∧ WellFormed u ∧ PinnedStep s u ∧
      Resumes cert.source.image d.sig.vars form.result vs rest u :=
  resume_control form (prepared_control cert d declared form path hit).2 wf envOK valueOK ops work

#print axioms prepared_resume
#print axioms route_control
#print axioms located_typing
#print axioms prepared_control
#print axioms begin_control
#print axioms resume_control
end Risp.Machine.Control
