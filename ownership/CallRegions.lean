import ReturnFrames
import MatchSafety
import GraphPositions

namespace Risp.Machine.CallRegions
open Risp.Core (Op Term Forest Program Ty)
open Risp.Core.Graph (Region Labels Handles BuildChild Describe describe describeChildren describeNode
  termRegion guardFor issue address)
open Risp.Core.Graph.Positions (Located Cursor)
open Risp.CallMachine (Label Value)

abbrev Builder := Op × BuildChild
abbrev Marked := Builder × Option Nat

def tag (env : Handles) (a : Builder) : Describe Marked := do
  match a.1 with
  | .share path => return (a,some (← issue (address path) false))
  | .reborrow x => return (a,some (← guardFor env x))
  | _ => return (a,none)

def prepend (env : Handles) (a : Marked) (tail : Region) : Describe Region := do
  match a.1.1,a.2 with
  | .share path,some g => return .seq (.action (.read (address path)) (.issue g (address path))) tail
  | _,_ => return .seq (← a.1.2 env) tail

def origin (env : Handles) (op : Op) (key : Option Nat) : Prop :=
  match op with
  | .share _ => key.isSome = true
  | .reborrow x => env.lookup x = key ∧ key.isSome = true
  | _ => key = none

private theorem tagged (env : Handles) (a : Builder)
    (ran : (tag env a).run before = .ok (out,after)) : out.1 = a ∧ origin env a.1 out.2 := by
  rcases a with ⟨op,build⟩
  cases op <;> simp [tag,origin,guardFor,issue,StateT.run,get,set,getThe,MonadStateOf.get,MonadStateOf.set,
    StateT.get,StateT.set,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure] at ran ⊢ <;>
    first | obtain ⟨rfl,rfl⟩ := ran; exact ⟨rfl,rfl⟩ | skip
  rename_i x
  split at ran <;> try contradiction
  rename_i g found
  cases key : env.lookup x with
  | none => rw [key] at found; contradiction
  | some n =>
    simp [key,StateT.pure,pure,Except.pure] at found
    subst g; cases ran; exact ⟨rfl,rfl,rfl⟩

inductive Alignment (rel : α → β → Prop) : List α → List β → Prop where
  | nil : Alignment rel [] []
  | cons : rel a b → Alignment rel as bs → Alignment rel (a::as) (b::bs)

private theorem tagged_list (env : Handles) (xs : List Builder)
    (run : (xs.mapM (tag env)).run before = .ok (ys,after)) :
    Alignment (fun x (y : Marked) => y.1 = x ∧ origin env x.1 y.2) xs ys := by
  induction xs generalizing before ys with
  | nil => cases run; exact .nil
  | cons a rest ih =>
    simp only [List.mapM_cons,StateT.run,bind,StateT.bind] at run
    cases h : (tag env a) before with
    | error err => simp [h,Except.bind] at run
    | ok pair =>
      rcases pair with ⟨first,next⟩
      cases j : (rest.mapM (tag env)) next with
      | error err => simp [h,j,Except.bind] at run
      | ok pair =>
        rcases pair with ⟨tail,last⟩
        simp [h,j,Except.bind] at run
        obtain ⟨rfl,rfl⟩ := run
        exact .cons (tagged env a h) (ih j)

def Piece (env : Handles) (a : Builder) (key : Option Nat) (reg : Region) : Prop :=
  match a.1,key with
  | .share path,some g => reg = .action (.read (address path)) (.issue g (address path))
  | _,_ => ∃ lo hi, (a.2 env).run lo = .ok (reg,hi)

private theorem prepended (env : Handles) (a : Marked) (tail : Region)
    (run : (prepend env a tail).run before = .ok (out,after)) :
    ∃ reg, out = .seq reg tail ∧ Piece env a.1 a.2 reg := by
  rcases a with ⟨⟨op,build⟩,key⟩
  cases op <;> cases key <;>
    first | exact ⟨_,by cases run; rfl,rfl⟩ | (
      cases h : (build env).run before with
      | error e => simp [StateT.run] at h; simp [prepend,StateT.run,bind,StateT.bind,h,Except.bind] at run
      | ok row =>
        obtain ⟨reg,done⟩ := row
        have eq : out = .seq reg tail := by
          simp [StateT.run] at h
          simp [prepend,StateT.run,StateT.bind,bind,h,Except.bind,StateT.pure,pure,Except.pure] at run
          exact run.1.symm
        exact ⟨reg,eq,before,done,h⟩)

inductive Parts (p : Program) (env : Handles) : List Term → List (Option Nat) → Region → Region → Prop where
  | nil : Parts p env [] [] last last
  | cons : origin env (describe p t).1 key → Piece env (describe p t) key reg →
      Parts p env ts keys rest final → Parts p env (t::ts) (key::keys) (.seq reg rest) final

private theorem children_eq (p : Program) (kids : Forest) :
    describeChildren p kids = (termsOf kids).map (describe p) := by
  cases kids with
  | nil => rfl
  | cons t ts => simp only [termsOf,describeChildren,List.map_cons,children_eq p ts]

private theorem parts_fold (ts : List Term) (rows : List Marked) (env : Handles) (p : Program)
    (ids : Alignment (fun x (y : Marked) => y.1 = x ∧ origin env x.1 y.2) (ts.map (describe p)) rows)
    (run : (rows.foldrM (prepend env) last).run before = .ok (reg,after)) :
    Parts p env ts (rows.map Prod.snd) reg last := by
  induction ts generalizing before rows reg after with
  | nil =>
    cases ids
    cases run
    exact .nil
  | cons t ts ih =>
    cases ids with
    | cons eq rest =>
      rename_i row rows
      simp only [List.foldrM_cons,StateT.run,StateT.bind,bind] at run
      cases lower : rows.foldrM (prepend env) last before with
      | error e => simp [lower,Except.bind] at run
      | ok pair =>
        obtain ⟨tail,mid⟩ := pair
        simp only [lower,Except.bind] at run
        obtain ⟨first,rfl,piece⟩ := prepended env row tail run
        rw [eq.1] at piece
        exact .cons eq.2 piece (ih rows rest lower)

/-- Direct-call regions evaluate exactly the source forest, left to right. The
    final action pins exactly the marked operands, including earlier reborrows.
    The same source-ordered forest is installed by the real CEK transition. -/
theorem direct_order (p : Program) (env : Handles) (ctx : Context) (name : String) (types : List Ty)
    (kids : Forest) (written : Risp.Core.OperandType) (m : Risp.Core.Module) (s : State)
    (source : (termRegion p env (.node (.call name types) written kids)).run before = .ok (reg,after))
    (work : s.work = .eval ctx (.node (.call name types) written kids) :: tail) :
    ∃ keys, Parts p env (termsOf kids) keys reg (.action .idle (.dispatch (keys.filterMap id))) ∧
      transition m s = .ok {s with work :=
        ((termsOf kids).map fun t => Task.charge (.eval ctx t)) ++
          [.dispatch (some ⟨name,types.map (Ty.subst ctx.substitution)⟩) (termsOf kids).length] ++ tail} := by
  change (do
    let rows ← (describeChildren p kids).mapM (tag env)
    rows.foldrM (prepend env) (.action .idle (.dispatch (rows.filterMap Prod.snd)))) before = _ at source
  cases tags : (List.mapM (tag env) (describeChildren p kids)) before with
  | error e => simp [bind,StateT.bind,tags,Except.bind] at source
  | ok pair =>
    obtain ⟨rows,mid⟩ := pair
    simp only [bind,StateT.bind,tags,Except.bind] at source
    have marked := tagged_list env _ tags
    rw [children_eq] at marked
    refine ⟨rows.map Prod.snd,?_,?_⟩
    · simpa only [List.filterMap_map,Function.comp_def,id_eq] using parts_fold (termsOf kids) rows env p marked source
    · simp [transition,work,perform,evaluate,schedule,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
        StateT.run,bind,pure,Except.bind,Except.pure]

/-- Segment boundaries after every source operand, through the dispatch point,
    in the actual immutable table accepted for the whole definition. -/
inductive Sites (g : Risp.Core.Graph.Positions.Table) (p : Program) (env : Handles) (pins : List Nat) :
    List Term → List (Option Nat) → Nat → Nat → Prop where
  | finish : g[i]? = some ⟨.idle,.dispatch pins,[k]⟩ → Sites g p env pins [] [] i k
  | next : origin env (describe p t).1 key → Piece env (describe p t) key reg →
      Located g reg i j → Sites g p env pins ts keys j k → Sites g p env pins (t::ts) (key::keys) i k

theorem locate (order : Parts p env ts keys reg (.action .idle (.dispatch pins))) (pos : Located g reg i k) :
    Sites g p env pins ts keys i k := by
  generalize lastEq : Region.action .idle (.dispatch pins) = last at order
  induction order generalizing i with
  | nil => cases lastEq; cases pos with | action site => exact .finish site
  | cons org piece _ ih =>
    cases pos with | seq head rest => exact .next org piece head (ih rest lastEq)

/-- The type checker allows only two sources of a descriptor. Each is included
    in the call's dispatch pin list, with a graph issue or a lexical reborrow. -/
theorem typed_descriptor (typed : Risp.Core.Typed p bs en t (.descriptor ty)) (tagged : origin env (describe p t).1 key) :
    ∃ g, key = some g ∧
      ((∃ path, t = .node (.share path) (.descriptor ty) .nil) ∨
       (∃ id, t = .node (.reborrow id) (.descriptor ty) .nil ∧ env.lookup id = some g)) := by
  cases typed with
  | node _ _ rule kids =>
    cases rule with
    | share member =>
      cases kids
      obtain ⟨g,same⟩ := Option.isSome_iff_exists.mp tagged
      exact ⟨g,same,.inl ⟨_,rfl⟩⟩
    | reborrow bound =>
      cases kids
      obtain ⟨prior,issued⟩ := tagged
      obtain ⟨g,same⟩ := Option.isSome_iff_exists.mp issued
      exact ⟨g,same,.inr ⟨_,rfl,prior.trans same⟩⟩

/-- A fresh share follows the owner's field path; a reborrow forwards the
    exact existing address, including borrowed datum-child selectors. -/
inductive Resolves (ctx : Context) : Op → Address → Prop where
  | share : ctx.locals.lookup path.root = some (.owner r) → Resolves ctx (.share path) ⟨r,path.fields,[]⟩
  | reborrow {binder : Nat} : ctx.locals.lookup binder = some (.handle a false) → Resolves ctx (.reborrow binder) a

theorem hold (m : Risp.Core.Module) (s : State) (wf : Prefix.WellFormed s)
    (whereFrom : Resolves ctx op a) (read : observed s.store a = some v)
    (work : s.work = .eval ctx (.node op written .nil) :: tail) :
    let next := {s with operands := .shared a :: s.operands,work := tail}
    transition m s = .ok next ∧ Prefix.WellFormed next ∧ Prefix.PinnedStep s next ∧
      Prefix.pins next = a :: Prefix.pins s ∧ observed next.store a = some v := by
  have visit := Match.dereference_observed (s := {s with work := []}) read
  unfold StateT.run at visit
  refine ⟨?_,⟨?_,wf.2.1,?_⟩,fun _ _ => rfl,rfl,read⟩
  · cases whereFrom with
    | share found =>
      simp [transition,work,perform,evaluate,termsOf,owner,found,visit,push,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]
    | reborrow found =>
      simp [transition,work,perform,evaluate,termsOf,handle,found,visit,push,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]
  · intro token
    simpa [currentAccount,work,deferred,payload,Risp.Cleanup.forest,Risp.Cleanup.count] using wf.1 token
  · intro addr mem
    change addr ∈ a :: Prefix.pins s at mem
    rcases List.mem_cons.mp mem with rfl | older
    · simp [read]
    · exact wf.2.2 addr older

/-- A path along the remaining arguments reaches the same loan's dispatch
    use without issuing that identity again. Nested calls may issue other loans. -/
inductive UntilDispatch (loans : Risp.Loans.Program n h) (g : Fin h) : Fin n → Prop where
  | stop : loans.event i = .dispatch ids → g ∈ ids → UntilDispatch loans g i
  | before : j ∈ loans.succ i → Risp.Loans.defines (loans.event i) g = false →
      UntilDispatch loans g j → UntilDispatch loans g i

theorem pending_live (checked : p.check = some live) (later : UntilDispatch p g i) :
    live i g = true := by
  have equations := (Risp.Loans.checker_parts checked).2.1
  induction later with
  | stop event mem =>
    rw [equations,event]
    simp [Risp.Loans.uses,mem]
  | before edge noDef rest ih =>
    rw [equations]
    have successor : (p.succ _).any (fun j => live j g) = true := List.any_eq_true.mpr ⟨_,edge,ih⟩
    simp [noDef,successor]

/-- The accepted loan analysis guarantees a still-issued abstract location
    for a held earlier actual at every reached point on such a suffix. -/
theorem checked_pending (c : Risp.Core.Graph.FlowProof) {i : Fin c.graph.nodes} {g : Fin c.graph.handles}
    {state : Risp.Loans.Handles c.graph.handles} (reached : Risp.Loans.Reach c.graph.loans i state) (later : UntilDispatch c.graph.loans g i) :
    ∃ target, state g = some target ∧ Risp.Flow.Within target (c.graph.loans.table g).place :=
  (Risp.Core.Graph.safe_loan_prefix c reached).1 g (pending_live c.protectedLoans later)

/-- An operand below the active argument prefix keeps its complete value over
    any checked segment, including suspended fields in a borrowed datum.
    Only the stack suffix is assumed. The equality of referents is derived. -/
theorem suspended (run : Returns.Trace m (fun u => ∃ active, u.operands = active ++ saved) n s out)
    (member : Operand.shared a ∈ saved) : observed s.store a = observed out.store a := by
  induction run with
  | stop => rfl
  | more _ suffix _ pin _ ih =>
    obtain ⟨active,ops⟩ := suffix
    have mem : Operand.shared a ∈ _ := List.mem_append_right active member
    have held : a ∈ Prefix.pins _ := List.mem_filterMap.mpr ⟨.shared a,ops ▸ mem,rfl⟩
    exact (pin a held).trans ih

/-- Indirect applications have no shared parameters. The pointer is evaluated
    first and the arguments follow in source order. The caller-side graph
    has no dispatch loan event for this operation. -/
inductive OwnedParts (p : Program) (env : Handles) : List Term → Region → Prop where
  | nil : OwnedParts p env [] .empty
  | cons : (termRegion p env t).run lo = .ok (r,hi) → OwnedParts p env ts rest →
      OwnedParts p env (t::ts) (.seq r rest)

private def prependOwned (env : Handles) (a : Builder) (tail : Region) : Describe Region := do
  return .seq (← a.2 env) tail

private theorem owned_fold (p : Program) (env : Handles) (ts : List Term)
    (ran : ((ts.map (describe p)).foldrM (prependOwned env) Region.empty).run lo =
      .ok (region,hi)) : OwnedParts p env ts region := by
  induction ts generalizing lo hi region with
  | nil => cases ran; exact .nil
  | cons t ts ih =>
    simp only [List.map_cons,List.foldrM_cons,StateT.run,bind,StateT.bind] at ran
    cases h : (ts.map (describe p)).foldrM (prependOwned env) Region.empty lo with
    | error e =>
      simp [h,Except.bind] at ran
    | ok pair =>
      obtain ⟨rest,mid⟩ := pair
      simp only [h,Except.bind,prependOwned,bind,StateT.bind] at ran
      cases current : (describe p t).2 env mid with
      | error e => rw [current] at ran; contradiction
      | ok pair =>
        obtain ⟨first,endState⟩ := pair
        rw [current] at ran
        cases ran
        exact .cons current (ih h)

theorem indirect_order (p : Program) (env : Handles) (ctx : Context) (types : List Ty) (result : Ty)
    (kids : Forest) (written : Risp.Core.OperandType) (m : Risp.Core.Module) (s : State)
    (source : (termRegion p env (.node (.invoke types result) written kids)).run before = .ok (reg,after))
    (work : s.work = .eval ctx (.node (.invoke types result) written kids) :: tail) :
    OwnedParts p env (termsOf kids) reg ∧ transition m s = .ok {s with work :=
      ((termsOf kids).map fun t => Task.charge (.eval ctx t)) ++ [.dispatch none types.length] ++ tail} := by
  constructor
  · apply owned_fold p env (termsOf kids)
    change ((describeChildren p kids).foldrM (prependOwned env) Region.empty).run before = _ at source
    simpa only [children_eq] using source
  · simp [transition,work,perform,evaluate,schedule,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
      StateT.run,bind,pure,Except.bind,Except.pure]

/-- The end of an argument list is the checker’s actual dispatch point.
    Every marked argument is still installed in the reached loan state. -/
theorem dispatch_ready (c : Risp.Core.Graph.FlowProof) {b : Risp.Core.Graph.Builder}
    (matching : Risp.Core.Graph.Matches entry b c.graph) (st : Risp.Core.Graph.Positions.AbstractState c)
    (reached : Risp.Core.Graph.Positions.Reached c st) (site : Sites b.nodes p env pins [] [] st.pc.val k) :
    ∀ id ∈ pins, ∃ (g : Fin c.graph.handles) (target : Risp.Flow.Place), g.val = id ∧ st.handles g = some target := by
  cases site with
  | finish final =>
    obtain ⟨point,atPC,_,loan,_⟩ := matching.points st.pc
    rw [final] at atPC
    cases atPC
    obtain ⟨next,step⟩ := (Risp.Core.Graph.safe_loan_prefix c reached.loans).2
    cases loanEq : c.graph.loans.event st.pc with
    | dispatch ids =>
      rw [loanEq] at loan step
      simp only [Risp.Core.Graph.rawEvent,Risp.Loans.Event.dispatch.injEq] at loan
      intro id mem
      rw [←loan] at mem
      obtain ⟨g,member,eq⟩ := List.mem_map.mp mem
      cases step with
      | dispatch live =>
        obtain ⟨target,found⟩ := live g member
        exact ⟨g,target,eq,found⟩
    | _ => simp [loanEq,Risp.Core.Graph.rawEvent] at loan

/-- The exact held-operand CEK boundary dispatches into its typed callee while
    the matched graph discharges every loan identity in the static call list. -/
theorem dispatch (module_ : Risp.Core.Graph.CheckedModule) (c : Risp.Core.Graph.FlowProof)
    {b : Risp.Core.Graph.Builder} (matching : Risp.Core.Graph.Matches entry b c.graph)
    (st : Risp.Core.Graph.Positions.AbstractState c) (reached : Risp.Core.Graph.Positions.Reached c st)
    (site : Sites b.nodes module_.source.image.program env pins [] [] st.pc.val k)
    (wf : Prefix.WellFormed s) (label : Label) (f : Risp.Core.Definition)
    (found : module_.source.image.defs.find? (·.label == label.name) = some f)
    (generics : f.sig.vars.length = label.args.length)
    (types : Formals.Args module_.source.image s (Formals.substitution f label) f.sig.params args)
    (work : s.work = .dispatch (some label) args.length :: tail) (stack : s.operands = args.reverse ++ vs) :
    let u := calleeState s f label args vs tail
    transition module_.source.image s = .ok u ∧ Prefix.WellFormed u ∧ Prefix.PinnedStep s u ∧
      Control.Holds module_.source.image u (Formals.context s f label args) (Risp.Core.formals f.sig.params) ∧
      ∀ id ∈ pins, ∃ (g : Fin c.graph.handles) (target : Risp.Flow.Place), g.val = id ∧ st.handles g = some target := by
  obtain ⟨step,safe,keep,locals⟩ := Formals.activate module_ wf label f found generics types (.inl ⟨work,stack⟩)
  exact ⟨step,safe,keep,locals,dispatch_ready c matching st reached site⟩

end Risp.Machine.CallRegions
#print axioms Risp.Machine.CallRegions.direct_order
#print axioms Risp.Machine.CallRegions.indirect_order
#print axioms Risp.Machine.CallRegions.locate
#print axioms Risp.Machine.CallRegions.typed_descriptor
#print axioms Risp.Machine.CallRegions.hold
#print axioms Risp.Machine.CallRegions.checked_pending
#print axioms Risp.Machine.CallRegions.suspended

#print axioms Risp.Machine.CallRegions.dispatch
