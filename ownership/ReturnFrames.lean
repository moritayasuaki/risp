import FormalEnvironment

/-! Physical call frames on the evaluator's explicit work and operand stacks.
A frame records the caller's root boundary at dispatch. The snapshot is a
proof object only. The evaluator continues to use its ordinary state. -/
namespace Risp.Machine.Returns

open Risp.Core (Module Definition Formal Ty Bounds)
open Risp.CallMachine (Label Value Typed)
open Risp.OwnedStore (Cell)
open Risp.Cleanup (Tree)
open Risp.Machine.Prefix (WellFormed PinnedStep CheckedPath Path)

structure Frame where
  cutoff : Nat
  snapshot : List (Nat × Cell)
  locals : List Nat
  saved : List Operand
  continuation : List Task
  result : Ty

def mark (s : State) (f : Definition) (label : Label) (args vs : List Operand) (tail : List Task) : Frame :=
  let block := formalBlock s.nextRoot ((f.sig.params.map Formal.id).zip args)
  ⟨s.nextRoot,s.store,block.owners.reverse.map Prod.fst,vs,tail,f.sig.result.subst (Formals.substitution f label)⟩

def Frame.Intact (f : Frame) (s : State) := ∀ r, r < f.cutoff → s.store.lookup r = f.snapshot.lookup r

def Chain : List Frame → Nat → Prop
  | [],_ => True
  | f :: fs,n => f.cutoff ≤ n ∧ Chain fs f.cutoff

def StackOK (fs : List Frame) (s : State) := Chain fs s.nextRoot ∧ ∀ f ∈ fs, f.Intact s

private theorem chain_weaken (fs : List Frame) (h : Chain fs lo) (le : lo ≤ hi) : Chain fs hi := by
  cases fs with
  | nil => trivial
  | cons f fs => exact ⟨Nat.le_trans h.1 le,h.2⟩

private theorem chain_bound (h : Chain fs n) (mem : f ∈ fs) : f.cutoff ≤ n := by
  induction fs generalizing n with
  | nil => contradiction
  | cons a fs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact h.1
    · exact Nat.le_trans (ih h.2 later) h.1

/-- These facts follow from argument transfer itself, for any arity and either
    kind of dispatch. A suspended reference points below every callee-owned root. -/
structure Layout (frame : Frame) : Prop where
  distinct : frame.locals.Nodup
  fresh : ∀ r ∈ frame.locals, frame.cutoff ≤ r
  savedBelow : ∀ a, Operand.shared a ∈ frame.saved → a.root < frame.cutoff

theorem push (cert : Risp.Core.Graph.CheckedModule) (wf : WellFormed s) (outer : StackOK hist s)
    (label : Label) (f : Definition) (found : cert.source.image.defs.find? (·.label == label.name) = some f)
    (generic : f.sig.vars.length = label.args.length)
    (types : Formals.Args cert.source.image s (Formals.substitution f label) f.sig.params args)
    (call : (s.work = .dispatch (some label) args.length :: tail ∧ s.operands = args.reverse ++ vs) ∨
      (s.work = .dispatch none args.length :: tail ∧ s.operands = args.reverse ++ .value (.function label) :: vs)) :
    let frame := mark s f label args vs tail
    let u := calleeState s f label args vs tail
    transition cert.source.image s = .ok u ∧ WellFormed u ∧ PinnedStep s u ∧
      Control.Holds cert.source.image u (Formals.context s f label args) (Risp.Core.formals f.sig.params) ∧
      u.operands = frame.saved ∧ u.work = .charge (.eval (Formals.context s f label args) f.body) ::
        .leave frame.locals :: frame.continuation ∧ Layout frame ∧ StackOK (frame :: hist) u := by
  obtain ⟨step,wf',pin,env⟩ := Formals.activate cert wf label f found generic types call
  let xs := (f.sig.params.map Formal.id).zip args
  obtain ⟨keys,bound,_⟩ := formal_keys s.nextRoot xs
  let frame := mark s f label args vs tail
  let u := calleeState s f label args vs tail
  have roots : frame.locals = (List.range' s.nextRoot (ownedArgs xs)).reverse := by
    simp only [frame,mark,List.map_reverse]
    exact congrArg List.reverse keys
  have below : s.nextRoot ≤ u.nextRoot := by
    change s.nextRoot ≤ (formalBlock s.nextRoot xs).next
    rw [bound]; omega
  have same := (callee_roots wf.2.1 f label args vs tail).2
  refine ⟨step,wf',pin,env,rfl,rfl,⟨?_,?_,?_⟩,⟨⟨below,outer.1⟩,?_⟩⟩
  · rw [roots]; exact (List.reverse_perm _).symm.nodup (List.nodup_range' 1)
  · intro r mem
    rw [roots,List.mem_reverse] at mem
    exact (List.mem_range'_1.mp mem).1
  · intro a mem
    have member : Operand.shared a ∈ s.operands := by
      change Operand.shared a ∈ vs at mem
      rcases call with ⟨_,op⟩ | ⟨_,op⟩ <;> simp [op,mem]
    have pinned : a ∈ Prefix.pins s := List.mem_filterMap.mpr ⟨.shared a,member,rfl⟩
    obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (wf.2.2 _ pinned)
    exact Formals.in_store wf.2.1 read
  · intro old mem r lt
    rcases List.mem_cons.mp mem with rfl | later
    · exact same r lt
    · exact (same r (Nat.lt_of_lt_of_le lt (chain_bound outer.1 later))).trans (outer.2 old later r lt)

/-- A checked execution retaining a stated frame property at every step. -/
inductive Trace (m : Module) (property : State → Prop) : Nat → State → State → Prop where
  | stop : WellFormed s → property s → Trace m property 0 s s
  | more : WellFormed s → property s → transition m s = .ok t → PinnedStep s t →
      Trace m property n t u → Trace m property (n+1) s u

theorem Trace.checked (tr : Trace m p n s t) : CheckedPath m n s t := by
  induction tr with
  | stop ok => exact .stop ok
  | more ok _ step pin _ ih => exact .more ok step pin ih

theorem Trace.weaken (h : Trace m p n s t) (imp : ∀ u, p u → q u) : Trace m q n s t := by
  induction h with
  | stop ok valid => exact .stop ok (imp _ valid)
  | more ok valid step pin _ ih => exact .more ok (imp _ valid) step pin ih

theorem Trace.endpoint (h : Trace m p n s t) : WellFormed t ∧ p t := by
  induction h with
  | stop ok valid => exact ⟨ok,valid⟩
  | more _ _ _ _ _ ih => exact ih

theorem Trace.prefix (h : Trace m p n s t) (run : Path m k s u) (within : k ≤ n) : p u := by
  induction h generalizing k u with
  | stop _ v => cases run with | stop => exact v | more _ _ => omega
  | more _ v st _ _ ih =>
    cases run with
    | stop => exact v
    | more step rest => rw [st] at step; cases step; exact ih rest (by omega)

private structure Stable (s t : State) : Prop where
  store : t.store = s.store
  operands : t.operands = s.operands
  root : t.nextRoot = s.nextRoot
  token : t.nextToken = s.nextToken
  activation : t.nextActivation = s.nextActivation

private theorem Stable.refl (s : State) : Stable s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem Stable.trans (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.store.trans h.store,g.operands.trans h.operands,g.root.trans h.root,g.token.trans h.token,
    g.activation.trans h.activation⟩

private theorem drain (m : Module) (s : State) (queue : List Tree) (tail : List Task) (ok : WellFormed s)
    (work : s.work = .clean queue :: tail) :
    ∃ n t, Trace m (Stable s) n s t ∧ t.work = tail := by
  cases queue with
  | nil =>
    let u : State := {s with work := tail}
    have step : transition m s = .ok u := by
      obtain ⟨_,_,_,_,_,_,jobs⟩ := s
      dsimp at work; subst jobs; rfl
    have wf : WellFormed u := by
      refine ⟨?_,ok.2⟩; intro token
      simpa [u,currentAccount,work,deferred] using ok.1 token
    exact ⟨1,u,.more ok (.refl s) step (fun _ _ => rfl) (.stop wf ⟨rfl,rfl,rfl,rfl,rfl⟩),rfl⟩
  | cons w ws =>
    obtain ⟨after,visit,account⟩ := visit_ok s tail (w::ws) work ok.1 (by simp)
    let u : State := {s with retired := after.retired,work := .clean after.work :: tail}
    have wf : WellFormed u := ⟨account,ok.2⟩
    have step : transition m s = .ok u := by
      obtain ⟨_,_,_,_,_,_,jobs⟩ := s
      dsimp at work; subst jobs; dsimp at visit
      simp only [transition,perform,StateT.run,StateT.bind,bind,pure,get,getThe,set,MonadStateOf.get,
        StateT.get,StateT.set,Except.bind,Except.pure,visit]
      rfl
    obtain ⟨steps,t,tr,last⟩ := drain m u after.work tail wf rfl
    have stable : Stable s u := ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨steps+1,t,.more ok (.refl s) step (fun _ _ => rfl)
      (tr.weaken fun _ h => stable.trans h),last⟩
termination_by Risp.Cleanup.workSize queue
decreasing_by subst_vars; exact Risp.Cleanup.clean_decreases visit

/-- The return operand and all older snapshots survive every destructor visit. -/
def Delivered (m : Module) (f : Frame) (hist : List Frame) (v : Value) (s : State) : Prop :=
  StackOK (f :: hist) s ∧ s.operands = .value v :: f.saved ∧ Typed m.program.globals v f.result

private theorem root_bound (ok : RootsOK s) (entry : s.store.lookup r = some c) : r < s.nextRoot := by
  obtain ⟨p,mem,heq⟩ := List.lookup_isSome_iff.mp (show (s.store.lookup r).isSome by rw [entry]; rfl)
  exact ok.2 _ (List.mem_map.mpr ⟨p,mem,(beq_iff_eq.mp heq).symm⟩)

/-- Unwind a material frame of an arbitrary nested (direct or indirect) call.
    The work list resumes its exact suspended continuation, with the ground return
    value on the old operands. At every intervening step all ancestral roots and
    shared operands retain their snapshot values, including interior locations. -/
theorem pop (m : Module) (s : State) (f : Frame) (hist : List Frame) (v : Value)
    (wf : WellFormed s) (layout : Layout f) (ready : Delivered m f hist v s)
    (work : s.work = .leave f.locals :: f.continuation)
    (bound : ∀ r ∈ f.locals, ∃ c, s.store.lookup r = some c) :
    ∃ n out, Trace m (Delivered m f hist v) n s out ∧ out.work = f.continuation ∧ StackOK hist out ∧
      (∀ r, out.store.lookup r = if r ∈ f.locals then none else s.store.lookup r) ∧
      out.nextRoot = s.nextRoot ∧ out.nextToken = s.nextToken ∧ out.nextActivation = s.nextActivation := by
  obtain ⟨live,q,detach,unique,kept,_⟩ := detach_preserves s.store wf.2.1.1 f.locals layout.distinct bound
  let u : State := {s with store := live,work := .clean q :: f.continuation}
  have step : transition m s = .ok u := by
    simp [u,transition,perform,work,detach,get,getThe,set,MonadStateOf.get,MonadStateOf.set,
      StateT.get,StateT.set,StateT.run,StateT.bind,bind,pure,Except.bind,Except.pure]
  obtain ⟨u',_,e,account,_,_,_,_⟩ := machine_leave_safe (m := m) wf.1 wf.2.1.1 work layout.distinct bound
  have sameState : u' = u := Except.ok.inj (e.symm.trans step)
  subst u'
  have oldRead (r : Nat) (lt : r < f.cutoff) : live.lookup r = s.store.lookup r := by
    have outside : r ∉ f.locals := fun h => (Nat.not_le_of_lt lt) (layout.fresh r h)
    simpa only [outside,if_false] using kept r
  have frozen : PinnedStep s u := by
    intro a pinned
    have saved : Operand.shared a ∈ f.saved := by
      simp only [Prefix.pins,ready.2.1,List.filterMap_cons] at pinned
      obtain ⟨op,mem,h⟩ := List.mem_filterMap.mp pinned
      cases op with
      | value _ => contradiction
      | shared b => cases h; exact mem
    simp only [observed,u,oldRead a.root (layout.savedBelow a saved)]
  have wf' : WellFormed u := by
    refine ⟨account,⟨unique,?_⟩,?_⟩
    · intro r inKeys
      change r < s.nextRoot
      obtain ⟨⟨k,c⟩,inside,eq⟩ := List.mem_map.mp inKeys
      dsimp at eq; subst k
      have present := Formals.lookup_of_unique_mem unique inside
      rw [kept] at present
      split at present <;> first | contradiction | exact root_bound wf.2.1 present
    · intro a mem
      have prior : a ∈ Prefix.pins s := mem
      rw [← frozen a prior]
      exact wf.2.2 a prior
  have intact : StackOK (f::hist) u := by
    refine ⟨ready.1.1,?_⟩
    intro old h r low
    have lim : old.cutoff ≤ f.cutoff := by
      rcases List.mem_cons.mp h with rfl | ances
      · exact Nat.le_refl _
      · exact chain_bound ready.1.1.2 ances
    exact (oldRead r (Nat.lt_of_lt_of_le low lim)).trans (ready.1.2 old h r low)
  obtain ⟨n,t,tr,last⟩ := drain m u q f.continuation wf' rfl
  have still (t : State) (h : Stable u t) : Delivered m f hist v t := by
    refine ⟨⟨h.root ▸ intact.1,?_⟩,h.operands.trans ready.2.1,ready.2.2⟩
    intro fr mem r lt
    rw [h.store]
    exact intact.2 fr mem r lt
  have final := tr.endpoint.2
  have stack := (still t final).1
  refine ⟨n+1,t,.more wf ready step frozen (tr.weaken still),last,
    ⟨chain_weaken hist stack.1.2 stack.1.1,fun old h => stack.2 old (List.mem_cons_of_mem _ h)⟩,
    ?_,final.root,final.token,final.activation⟩
  intro r
  rw [final.store]; exact kept r

/-- The caller's complete lexical shape, including partial moves, is recovered
    from the snapshot. No operation in the unwinding segment changes an older
    caller cell. Any readable address, including a projected datum field, still
    reads the identical value. -/
theorem restored (before out : State) (f : Definition) (l : Label) (args vs : List Operand) (tail : List Task)
    (base : RootsOK before) (ctx : Context) (locals : Control.Holds m before ctx env)
    (stack : StackOK (mark before f l args vs tail :: hist) out) :
    Control.Holds m out ctx env ∧ ∀ a v, observed before.store a = some v → observed out.store a = some v := by
  have below : before.nextRoot ≤ out.nextRoot := stack.1.1
  have same : ∀ r, r < before.nextRoot → out.store.lookup r = before.store.lookup r :=
    stack.2 _ List.mem_cons_self
  constructor
  · intro j kind entry
    have h := locals j kind entry
    cases kind with
    | owner t writable =>
      obtain ⟨r,c,localAt,atRoot,shape⟩ := h
      exact ⟨r,c,localAt,(same r (root_bound base atRoot)).trans atRoot,shape⟩
    | handle t unique =>
      obtain ⟨a,localAt,low⟩ := h
      exact ⟨a,localAt,Nat.lt_of_lt_of_le low below⟩
  · intro a v read
    simpa only [observed,same a.root (Formals.in_store base read)] using read

/-- Each suspended scope keeps its reverse destruction list installed. The
    root ceiling is the younger caller's allocation boundary. A moved value
    may leave a hole in its cell without removing the root itself. -/
def Scopes : List Frame → Nat → State → Prop
  | [],_,_ => True
  | f::fs,n,s => Layout f ∧ (∀ r ∈ f.locals, r < n ∧ ∃ c, s.store.lookup r = some c) ∧ Scopes fs f.cutoff s

def Frames (hist : List Frame) (s : State) := StackOK hist s ∧ Scopes hist s.nextRoot s

theorem empty (s : State) : Frames [] s := ⟨⟨trivial,by simp⟩,trivial⟩

private theorem scope_transfer (chain : Chain fs bound) (old : Scopes fs bound s) (growth : bound ≤ after)
    (same : ∀ r, r < bound → t.store.lookup r = s.store.lookup r) : Scopes fs after t := by
  induction fs generalizing bound after with
  | nil => trivial
  | cons f fs ih =>
    refine ⟨old.1,?_,ih chain.2 old.2.2 (Nat.le_refl _) (fun r lt => same r (Nat.lt_of_lt_of_le lt chain.1))⟩
    intro r mem
    obtain ⟨low,c,atRoot⟩ := old.2.1 r mem
    exact ⟨Nat.lt_of_lt_of_le low growth,c,(same r low).trans atRoot⟩

/-- Installing the actual formal block makes every fresh root resident and
    preserves each older frame's list of pending destructors. -/
theorem push_scopes (roots : RootsOK s) (old : Frames hist s)
    (f : Definition) (label : Label) (args vs : List Operand) (tail : List Task)
    (layout : Layout (mark s f label args vs tail))
    (inserted : StackOK (mark s f label args vs tail :: hist) (calleeState s f label args vs tail)) :
    Frames (mark s f label args vs tail :: hist) (calleeState s f label args vs tail) := by
  obtain ⟨fresh,same⟩ := callee_roots roots f label args vs tail
  refine ⟨inserted,layout,?_,scope_transfer old.1.1 old.2 (Nat.le_refl _) same⟩
  intro r member
  obtain ⟨⟨key,c⟩,mem,e⟩ := List.mem_map.mp member
  dsimp at e; subst key
  have installed : (calleeState s f label args vs tail).store.lookup r = some c :=
    Formals.lookup_of_unique_mem fresh.1 (List.mem_append_left _ mem)
  exact ⟨root_bound fresh installed,c,installed⟩

/-- A nested return needs no extra scope layout, root liveness or alias premise
    once the frame stack is available. Every concrete prefix during unwinding
    leaves the entire outer stack live for the next return. -/
theorem pop_scopes (m : Module) (s : State) (f : Frame) (hist : List Frame) (v : Value)
    (wf : WellFormed s) (frames : Frames (f::hist) s) (typed : Typed m.program.globals v f.result)
    (stack : s.operands = .value v :: f.saved) (work : s.work = .leave f.locals :: f.continuation) :
    ∃ n out, Trace m (fun t => Delivered m f hist v t ∧ Frames hist t) n s out ∧
      out.work = f.continuation ∧ (∀ r, out.store.lookup r = if r ∈ f.locals then none else s.store.lookup r) := by
  obtain ⟨n,t,tr,last,_,remaining,_,_,_⟩ := pop m s f hist v wf frames.2.1
    ⟨frames.1,stack,typed⟩ work (fun r hr => (frames.2.2.1 r hr).2)
  refine ⟨n,t,tr.weaken ?_,last,remaining⟩
  intro u delivered
  have ordered := delivered.1.1
  have keep (r) (lt : r < f.cutoff) : u.store.lookup r = s.store.lookup r :=
    (delivered.1.2 f List.mem_cons_self r lt).trans (frames.1.2 f List.mem_cons_self r lt).symm
  exact ⟨delivered,⟨chain_weaken hist ordered.2 ordered.1,fun g h => delivered.1.2 g (List.mem_cons_of_mem _ h)⟩,
    scope_transfer frames.1.1.2 frames.2.2.2 ordered.1 keep⟩

private theorem instantiated_result (f : Definition) (l : Label)
    (inst : f.sig.instantiate [] l.args = some sg) :
    f.sig.result.subst (Formals.substitution f l) = sg.result := by
  unfold Risp.Core.Sig.instantiate at inst
  simp only [guard] at inst
  split at inst <;> try contradiction
  split at inst <;> try contradiction
  cases inst
  simp [Formals.substitution,Formals.zip_subst,Risp.Core.Generics.bindings]

/-- At a direct call site, the source rule and its ground type substitution
    compute exactly the same return type as the material frame. -/
theorem direct_result (cert : Risp.Core.Graph.CheckedModule) (s : State) (f : Definition) (ctx : Context)
    (name : String) (ts : List Ty) (args vs : List Operand) (tail : List Task)
    (found : cert.source.image.defs.find? (·.label == name) = some f)
    (rule : Risp.Core.Rule cert.source.image.program bs env (.call name ts) req (.value want))
    (outer : Risp.Core.Generics.RespectsCopy bs ctx.substitution) :
    (mark s f ⟨name,ts.map (Ty.subst ctx.substitution)⟩ args vs tail).result = want.subst ctx.substitution := by
  have valid := cert.source.valid
  simp only [Risp.Core.Module.valid,Bool.and_eq_true,List.all_eq_true] at valid
  have sigScoped : f.sig.scoped = true := (valid.2 f (List.mem_of_find?_eq_some found)).1.1
  cases rule with
  | call declared checked =>
    simp only [Risp.Core.Module.program,found,Option.map_some,Option.some.injEq] at declared
    subst_vars
    exact instantiated_result f ⟨name,ts.map (Ty.subst ctx.substitution)⟩
      (Risp.Core.Generics.nested_instantiation sigScoped outer checked)

/-- A function pointer's checked runtime type identifies the result of its
    indirect call, even when the pointer was passed through other functions. -/
theorem indirect_result (m : Module) (s : State) (f : Definition) (label : Label)
    (args vs : List Operand) (tail : List Task)
    (found : m.defs.find? (·.label == label.name) = some f)
    (callable : Typed m.program.globals (.function label) (.function input result)) :
    (mark s f label args vs tail).result = result := by
  cases callable with
  | function signature _ =>
    apply instantiated_result f label
    simpa [Risp.CallMachine.Label.signature,Risp.Core.Module.program,found] using signature

/-- After all cleanups, the same machine consumes a callee's result in a
    caller branch, sequence or local initializer and enters its typed continuation. -/
theorem resume (m : Module) (before exit : State) (f : Definition) (label : Label)
    (args vs : List Operand) (form : Control.Form) (ctx : Context) (roots : List Nat)
    (tail : List Task) (hist : List Frame) (v : Value)
    (caller : RootsOK before) (locals : Control.Holds m before ctx env)
    (source : Risp.Core.Typed m.program bs env form.term (.value form.result))
    (result : f.sig.result.subst (Formals.substitution f label) = form.input.subst ctx.substitution)
    (wf : WellFormed exit) :
    let record := mark before f label args vs (form.frame ctx roots ++ tail)
    Layout record → Delivered m record hist v exit →
      exit.work = .leave record.locals :: record.continuation →
      (∀ r ∈ record.locals, ∃ c, exit.store.lookup r = some c) →
      ∃ n out next, Trace m (Delivered m record hist v) n exit out ∧
        transition m out = .ok next ∧ WellFormed next ∧ PinnedStep out next ∧
        Control.Resumes m bs form.result vs tail next := by
  dsimp only
  intro layout ready work bound
  obtain ⟨n,out,tr,work',_,_,_,_,_⟩ := pop m exit _ hist v wf layout ready work bound
  obtain ⟨wfOut,stack,operands,typed⟩ := tr.endpoint
  have restore := (restored before out f label args vs _ caller ctx locals stack).1
  rw [show (mark before f label args vs (form.frame ctx roots ++ tail)).result = _ from result] at typed
  obtain ⟨next,step,wfNext,pinned,active⟩ := Control.resume_control form (Control.split_typing form source).2
    wfOut restore typed operands work'
  exact ⟨n,out,next,tr,step,wfNext,pinned,active⟩

/-- The outer driver owns each portable input's backing cell and returns one
    value. Its own cleanup continuation is empty. -/
def hostFrame (mid : State) (result : Ty) : Frame :=
  ⟨0,[],(mid.store.map Prod.fst).reverse,[],[],result⟩

private theorem host_frames (roots : RootsOK mid) (result : Ty) : Frames [hostFrame mid result] mid := by
  refine ⟨⟨⟨Nat.zero_le _,trivial⟩,?_⟩,⟨?_,fun _ _ => Nat.zero_le _,by simp [hostFrame]⟩,?_,trivial⟩
  · intro f mem k low
    simp only [List.mem_singleton] at mem
    subst f; exact absurd low (Nat.not_lt_zero _)
  · exact (List.reverse_perm _).symm.nodup roots.1
  · intro r h
    have mem := List.mem_reverse.mp h
    obtain ⟨⟨k,c⟩,inStore,eq⟩ := List.mem_map.mp mem
    dsimp at eq; subst k
    exact ⟨roots.2 _ mem,c,Formals.lookup_of_unique_mem roots.1 inStore⟩

/-- Successful preparation and portable request validation install both
    physical frames via the real host driver. No frame assumptions are required. -/
theorem prepared (cert : Risp.Core.Graph.CheckedModule) (label : Label) (inputs : List Risp.Host.Input)
    (request : initial cert.source.image label inputs = .ok start) :
    ∃ (u : State) (callee host : Frame) (f : Definition) (ctx : Context) (sig : Risp.Core.Sig), Execution cert.source.image start u ∧ WellFormed u ∧ Frames [callee,host] u ∧
      u.work = [.charge (.eval ctx f.body),.leave callee.locals,.leave host.locals] ∧
      Control.Holds cert.source.image u ctx (Risp.Core.formals f.sig.params) ∧
      label.signature cert.source.image.program.globals = some sig ∧ callee.result = sig.result ∧ host.result = sig.result ∧
      callee.continuation = [.leave host.locals] ∧ host.continuation = [] ∧ callee.saved = [] ∧ host.saved = [] := by
  obtain ⟨d⟩ := Formals.prepared_dispatch cert label inputs request
  let host := hostFrame d.mid d.ground.result
  let jobs := [Task.leave host.locals]
  let f := mark d.mid d.f label d.args [] jobs
  have prior := host_frames d.wf.2.1 d.ground.result
  have call : d.mid.work = .dispatch (some label) d.args.length :: jobs ∧ d.mid.operands = d.args.reverse ++ [] :=
    ⟨d.work,by simpa using d.operands⟩
  obtain ⟨step,wf,_,locals,_,_,layout,installed⟩ := push cert d.wf prior.1 label d.f d.found d.generics d.types (.inl call)
  have enter : Execution cert.source.image d.mid (calleeState d.mid d.f label d.args [] jobs) :=
    .more (by simp [Risp.Machine.step,StateT.run,step,bind,Except.bind,pure,Except.pure]) .stop
  exact ⟨_,f,host,d.f,_,d.ground,chain d.ran enter,wf,push_scopes d.wf.2.1 prior d.f label d.args [] jobs layout installed,
    rfl,locals,d.signature,instantiated_result _ _ d.instantiated,rfl,rfl,rfl,rfl,rfl⟩

private theorem checked_append (p : CheckedPath m n s t) (q : CheckedPath m k t u) : CheckedPath m (n+k) s u := by
  induction p with
  | stop => simpa using q
  | more wf step pin _ ih => simpa [Nat.succ_add] using CheckedPath.more wf step pin (ih q)

/-- A typed result on the two prepared frames reaches an actual externally
    returned value, after both complete destruction queues, at every excess fuel. -/
theorem finish (m : Module) (s : State) (callee host : Frame) (v : Value)
    (wf : WellFormed s) (frames : Frames [callee,host] s) (typed : Typed m.program.globals v callee.result)
    (sameType : callee.result = host.result) (stack : s.operands = [.value v])
    (work : s.work = [.leave callee.locals,.leave host.locals])
    (calleeTail : callee.continuation = [.leave host.locals]) (hostTail : host.continuation = [])
    (calleeStack : callee.saved = []) (hostStack : host.saved = []) :
    ∃ n out, CheckedPath m n s out ∧ returned out = some v ∧ ∀ spare, run m (n+spare) s = .ok v := by
  obtain ⟨n,mid,p,atHost,_⟩ := pop_scopes m s callee [host] v wf frames typed
    (by simpa only [calleeStack] using stack) (by simpa only [calleeTail] using work)
  obtain ⟨wf',delivered,older⟩ := p.endpoint
  have ops : mid.operands = .value v :: host.saved := by simpa only [calleeStack,hostStack] using delivered.2.1
  obtain ⟨k,out,q,exits,_⟩ := pop_scopes m mid host [] v wf' older (sameType ▸ typed) ops
    (by simpa only [calleeTail,hostTail] using atHost)
  have done : returned out = some v := by
    simp only [returned,exits,hostTail,q.endpoint.2.1.2.1,hostStack]
  have path := checked_append p.checked q.checked
  exact ⟨n+k,out,path,done,fun _ => path.real_return done⟩

end Risp.Machine.Returns

#print axioms Risp.Machine.Returns.push
#print axioms Risp.Machine.Returns.pop
#print axioms Risp.Machine.Returns.restored
#print axioms Risp.Machine.Returns.Trace.prefix

#print axioms Risp.Machine.Returns.direct_result
#print axioms Risp.Machine.Returns.indirect_result
#print axioms Risp.Machine.Returns.resume

#print axioms Risp.Machine.Returns.push_scopes
#print axioms Risp.Machine.Returns.pop_scopes

#print axioms Risp.Machine.Returns.prepared
#print axioms Risp.Machine.Returns.finish
