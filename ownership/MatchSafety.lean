import ControlSafety

namespace Risp.Machine.Match
open Risp.Core (Term Patterns)
open Risp.Stdlib (Datum)
open Risp.Cleanup (count forest occurrence retiredCount)
open Risp.OwnedStore (tokens valueTree datumTree pack unpack atPath)
open Risp.CallMachine (Value)

structure Arms where
  nil : Term
  bool : Term
  num : Term
  sym : Term
  cons : Term

def Arms.list (a : Arms) := [a.nil,a.bool,a.num,a.sym,a.cons]
def choice (a : Arms) (ids : Patterns) (ref : Option Address) (d : Datum) :=
  selectArm ids ref a.nil a.bool a.num a.sym a.cons d

abbrev Selected := Nat × Term × List (Nat × Operand)

def matchContext (s : State) (ctx : Context) (sel : Selected) : Context :=
  {ctx with locals := (formalBlock s.nextRoot sel.2.2).locals.reverse ++ ctx.locals}

def resume (s : State) (ctx : Context) (sel : Selected) (vs : List Operand)
    (retired : List Nat) (tail : List Task) : State :=
  let block := formalBlock s.nextRoot sel.2.2
  let ctx := matchContext s ctx sel
  {boundState s sel.2.2 with
    operands := vs
    retired := retired
    work := .charge (.eval ctx sel.2.1) :: .leave (block.owners.reverse.map Prod.fst) :: tail}

theorem dereference_observed {a : Address} (good : observed s.store a = some v) :
    (dereference a).run s = .ok (v,s) := by
  cases root : s.store.lookup a.root with
  | none => simp [observed,root] at good
  | some c =>
    cases slot : atPath c a.fields with
    | none => simp [observed,root,slot] at good
    | some part =>
      cases val : unpack part with
      | none => simp [observed,root,slot,val] at good
      | some w =>
        by_cases none : a.children.isEmpty = true
        · simp [observed,root,slot,val,none] at good
          subst v
          simp [dereference,cell,root,slot,val,none,get,getThe,MonadStateOf.get,StateT.get,StateT.run,StateT.bind,StateT.pure,bind,Except.bind,pure,Except.pure]
        · cases w <;> simp [observed,root,slot,val,none] at good
          rename_i d
          cases result : descend d a.children with
          | none => simp [result] at good
          | some child =>
            simp [result] at good
            subst v
            simp [dereference,cell,root,slot,val,none,result,get,getThe,MonadStateOf.get,StateT.get,StateT.run,StateT.bind,StateT.pure,bind,Except.bind,pure,Except.pure]

private theorem split_owned (d : Datum) (i : Nat) (arms : Arms) (ids : Patterns) :
    occurrence i (choice arms ids none d).1 +
      forest i ((choice arms ids none d).2.2.map (fun p => payload p.2)) =
        count i (valueTree (.datum d)) := by
  cases d <;> simp [choice,selectArm,forest,payload,valueTree,datumTree,count,Nat.add_assoc]

private theorem borrowed_counts (d : Datum) (i : Nat) (a : Address) (arms : Arms) (ids : Patterns) :
    forest i ((choice arms ids (some a) d).2.2.map (fun p => payload p.2)) = 0 := by
  cases d <;> simp [choice,selectArm,forest,payload,valueTree,count]

private theorem spent (xs : List Nat) (mem : t ∈ xs) : retiredCount t xs > 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [retiredCount,occurrence]; omega
    · have := ih tail
      simp only [retiredCount]
      omega

theorem can_retire (ok : Accounted s) (top : s.operands = .value (.datum d) :: vs)
    (arms : Arms) (ids : Patterns) : (choice arms ids none d).1 ∉ s.retired := by
  let id := (choice arms ids none d).1
  intro mem
  have duplicate := spent s.retired mem
  have total := ok id
  have divide := split_owned d id arms ids
  simp [id,occurrence] at divide
  simp only [currentAccount,top,List.map_cons,forest,payload,id] at total
  split at total <;> omega

theorem owned_step (ok : Accounted s) (top : s.operands = .value (.datum d) :: vs)
    (active : s.work = .inspect ctx ids none (Arms.list arms) :: tail) :
    transition m s = .ok (resume s ctx (choice arms ids none d) vs
      ((choice arms ids none d).1 :: s.retired) tail) := by
  have fresh := can_retire ok top arms ids
  cases d <;> simp [choice,selectArm] at fresh <;>
    simp [transition,active,perform,inspect,Arms.list,wordValue,pop,top,selectArm,choice,retire,fresh,bindRoots,
      schedule,resume,matchContext,boundState,get,getThe,set,modify,modifyGet,MonadStateOf.get,MonadStateOf.set,MonadStateOf.modifyGet,
      StateT.get,StateT.set,StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]

theorem borrowed_step (value : observed s.store a = some (.datum d))
    (active : s.work = .inspect ctx ids (some a) (Arms.list arms) :: tail) :
    transition m s = .ok (resume s ctx (choice arms ids (some a) d) s.operands s.retired tail) := by
  have read := dereference_observed (s := {s with work := []}) (a := a) value
  simp only [StateT.run] at read
  cases d <;> simp [transition,active,perform,inspect,Arms.list,read,selectArm,choice,bindRoots,
    schedule,resume,matchContext,boundState,get,getThe,set,modify,modifyGet,MonadStateOf.get,MonadStateOf.set,MonadStateOf.modifyGet,
    StateT.get,StateT.set,StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]


private theorem owned_account (balance : Accounted s) (top : s.operands = .value (.datum d) :: vs)
    (active : s.work = .inspect ctx ids none (Arms.list arms) :: tail) :
    Accounted (resume s ctx (choice arms ids none d) vs ((choice arms ids none d).1::s.retired) tail) := by
  intro t
  let selected := choice arms ids none d
  have before := balance t
  have children := formal_tokens s.nextRoot t selected.2.2
  have divide := split_owned d t arms ids
  simp only [payload] at divide
  change _ = if t < s.nextToken then 1 else 0
  rw [←before]
  dsimp only [selected] at children
  simp [currentAccount,top,active,resume,boundState,deferred,forest,retiredCount,
    payload,List.map_reverse,forest_append,forest_reverse,children]
  omega

private theorem borrowed_account (balance : Accounted s)
    (active : s.work = .inspect ctx ids (some addr) (Arms.list arms) :: tail) :
    Accounted (resume s ctx (choice arms ids (some addr) d) s.operands s.retired tail) := by
  intro t
  have children := formal_tokens s.nextRoot t (choice arms ids (some addr) d).2.2
  rw [borrowed_counts] at children
  change _ = if t < s.nextToken then 1 else 0
  rw [←balance t]
  simp [currentAccount,active,resume,boundState,deferred,forest_append,forest_reverse,children]

/-- Resolving an address in the old heap determines an allocated old root.
Fresh pattern-formal installation preserves its fields and child selectors. -/
private theorem still_observed (rootOK : RootsOK s) (live : (observed s.store a).isSome)
    (sel : Selected) (vs : List Operand) (retired : List Nat) (tail : List Task) :
    observed (resume s ctx sel vs retired tail).store a = observed s.store a := by
  cases found : s.store.lookup a.root with
  | none => simp [observed,found] at live
  | some part =>
    obtain ⟨front,rest,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have low := rootOK.2 a.root (by rw [eq]; simp)
    have stable := (bound_roots rootOK sel.2.2).2 _ low
    unfold observed
    change ((boundState s sel.2.2).store.lookup a.root).bind _ = _
    rw [stable]
    rfl

private theorem kept (wf : Prefix.WellFormed s) (sel : Selected) :
    Prefix.PinnedStep s (resume s ctx sel vs retired tail) := by
  intro a inside
  exact (still_observed wf.2.1 (wf.2.2 a inside) sel vs retired tail).symm

private theorem match_invariant (wf : Prefix.WellFormed s) (sel : Selected)
    (account : Accounted (resume s ctx sel vs retired tail))
    (samePins : Prefix.pins (resume s ctx sel vs retired tail) = Prefix.pins s) :
    Prefix.WellFormed (resume s ctx sel vs retired tail) ∧
    Prefix.PinnedStep s (resume s ctx sel vs retired tail) := by
  have stable := kept (ctx := ctx) (vs := vs) (retired := retired) (tail := tail) wf sel
  refine ⟨⟨account,(bound_roots wf.2.1 sel.2.2).1,?_⟩,stable⟩
  intro a live
  rw [samePins] at live
  rw [←stable a live]
  exact wf.2.2 a live

/-- Owned matches consume the entire outer constructor once. Its children are
transferred to new owners and every previously pending pin remains intact. -/
theorem owned_progress_preservation (wf : Prefix.WellFormed s)
    (top : s.operands = .value (.datum d) :: vs)
    (active : s.work = .inspect ctx ids none (Arms.list arms) :: tail) :
    let sel := choice arms ids none d
    let u := resume s ctx sel vs (sel.1 :: s.retired) tail
    transition m s = .ok u ∧ Prefix.WellFormed u ∧ Prefix.PinnedStep s u := by
  refine ⟨owned_step wf.1 top active,match_invariant wf _ (owned_account wf.1 top active) ?_⟩
  simp [Prefix.pins,top,resume]

/-- A borrowed match inspects the allocated value without retiring its identity.
All old slots, including the one denoted by the scrutinized address, survive. -/
theorem shared_progress_preservation (wf : Prefix.WellFormed s)
    (live : observed s.store a = some (.datum d))
    (active : s.work = .inspect ctx ids (some a) (Arms.list arms) :: tail) :
    let sel := choice arms ids (some a) d
    let u := resume s ctx sel s.operands s.retired tail
    transition m s = .ok u ∧ Prefix.WellFormed u ∧ Prefix.PinnedStep s u ∧
      observed u.store a = some (.datum d) ∧ u.retired = s.retired := by
  have balance := borrowed_account (d := d) wf.1 active
  obtain ⟨inner,pins⟩ := match_invariant wf _ balance rfl
  refine ⟨borrowed_step live active,inner,pins,?_,rfl⟩
  exact (still_observed wf.2.1 (by simp [live]) _ _ _ _).trans live

private theorem descend_append (d : Datum) (p q : List Bool) :
    descend d (p++q) = (descend d p).bind (fun t => descend t q) := by
  induction p generalizing d with
  | nil => rfl
  | cons bit rest ih =>
    cases d <;> try rfl
    rename_i _ head tail
    exact ih (if bit then tail else head)

def child (a : Address) (side : Bool) : Address :=
  {a with children := a.children ++ [side]}

/-- A child handle keeps the same owner root and pair fields; the new datum
selector reaches the actual child even when the parent is already deep inside
another borrowed datum. -/
theorem child_observed {id : Nat} (seen : observed store a = some (.datum (.cons id h t))) (side : Bool) :
    observed store (child a side) = some (.datum (if side then t else h)) := by
  cases root : store.lookup a.root with
  | none => simp [observed,root] at seen
  | some c =>
    cases slot : atPath c a.fields with
    | none => simp [observed,root,slot] at seen
    | some part =>
      cases val : unpack part with
      | none => simp [observed,root,slot,val] at seen
      | some v =>
        cases path : a.children with
        | nil =>
          simp [observed,root,slot,val,path] at seen
          subst v
          simp [observed,child,root,slot,val,path,descend]
        | cons bit rest =>
          cases v <;> simp [observed,root,slot,val,path] at seen
          rename_i d
          cases got : descend d (bit::rest) with
          | none => simp [got] at seen
          | some node =>
            simp [got] at seen
            subst node
            have extended : descend d (a.children ++ [side]) = some (if side then t else h) := by
              rw [descend_append,path,got]
              rfl
            have nonempty : (a.children ++ [side]).isEmpty = false := by simp [path]
            simp [observed,child,root,slot,val,extended,nonempty]

theorem borrowed_cons_children {id : Nat} (seen : observed s.store a = some (.datum (.cons id h t))) :
    let sel := choice arms ids (some a) (.cons id h t)
    let u := resume s ctx sel s.operands s.retired tail
    u.store = s.store ∧ u.nextRoot = s.nextRoot ∧ u.retired = s.retired ∧
    u.work = .charge (.eval {ctx with locals :=
      (ids.tailId,.handle (child a true) false)::(ids.headId,.handle (child a false) false)::ctx.locals}
      arms.cons) :: .leave [] :: tail ∧
    observed u.store (child a false) = some (.datum h) ∧
    observed u.store (child a true) = some (.datum t) := by
  exact ⟨rfl,rfl,rfl,rfl,child_observed seen false,child_observed seen true⟩

theorem owned_cons_children (s : State) (arms : Arms) (ids : Patterns) (id : Nat) (h t : Datum) :
    let sel := choice arms ids none (.cons id h t)
    let u := resume s ctx sel vs (id::s.retired) tail
    u.nextRoot = s.nextRoot + 2 ∧ u.retired = id :: s.retired ∧
    u.store.lookup s.nextRoot = some (pack (.datum h)) ∧
    u.store.lookup (s.nextRoot+1) = some (pack (.datum t)) ∧
    u.work = .charge (.eval {ctx with locals :=
      (ids.tailId,.owner (s.nextRoot+1))::(ids.headId,.owner s.nextRoot)::ctx.locals} arms.cons) ::
      .leave [s.nextRoot+1,s.nextRoot] :: tail := by
  dsimp [choice,selectArm,resume,matchContext,boundState,formalBlock]
  simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self s.nextRoot))]

def branchEnv (env : Risp.Core.Env) (ids : Patterns) (ref : Option Address) : Datum → Risp.Core.Env
  | .nil _ => env
  | .bool .. => (ids.boolId,.owner .bool false)::env
  | .num .. => (ids.numId,.owner .word false)::env
  | .sym .. => (ids.symId,.owner .symbol false)::env
  | .cons .. =>
    let slot := if ref.isSome then Risp.Core.Slot.handle .datum false else .owner .datum false
    (ids.headId,slot)::(ids.tailId,slot)::env

/-- The operationally selected arm is one of the original structurally checked
bodies, in exactly the static environment of its tag. -/
theorem selected_arm_typed (d : Datum) (ref : Option Address)
    (allTyped : Risp.Core.Children prog bs (arms.list.foldr Risp.Core.Forest.cons .nil)
      (Risp.Core.armRequests env ids ref.isSome ty)) :
    Risp.Core.Typed prog bs (branchEnv env ids ref d) (choice arms ids ref d).2.1 (.value ty) := by
  cases allTyped with | cons nilOK tail => cases tail with | cons boolOK tail =>
    cases tail with | cons numOK tail => cases tail with | cons symOK tail =>
      cases tail with | cons consOK tail =>
        cases d <;> cases ref <;> assumption

private theorem old_context (rootOK : RootsOK s) (old : Control.Holds m s ctx env) (sel : Selected) :
    Control.Holds m (resume s ctx sel vs retired tail) ctx env := by
  intro i slot inEnv
  have same := (bound_roots rootOK sel.2.2).2
  have next := (formal_keys s.nextRoot sel.2.2).2.1
  have bound : s.nextRoot ≤ (resume s ctx sel vs retired tail).nextRoot := by
    change _ ≤ (formalBlock s.nextRoot sel.2.2).next
    rw [next]; exact Nat.le_add_right ..
  have entry := old i slot inEnv
  cases slot with
  | handle ty unique =>
    obtain ⟨a,found,low⟩ := entry
    exact ⟨a,found,Nat.lt_of_lt_of_le low bound⟩
  | owner ty mutable =>
    obtain ⟨r,c,binding,found,shape⟩ := entry
    obtain ⟨front,rest,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨r,c,binding,(same r (rootOK.2 r (by rw [eq]; simp))).trans found,shape⟩

private theorem add_owner {i : Nat} (old : Control.Holds m s ctx env)
    (found : s.store.lookup r = some (pack v))
    (typed : Risp.CallMachine.Typed m.program.globals v (ty.subst ctx.substitution)) :
    Control.Holds m s {ctx with locals := (i,.owner r)::ctx.locals} ((i,.owner ty false)::env) := by
  intro j slot decl
  by_cases same : j = i
  · subst j; simp at decl; subst slot; exact ⟨r,pack v,by simp,found,Risp.OwnedStore.pack_shaped typed⟩
  · have miss := beq_eq_false_iff_ne.mpr same
    simp only [List.lookup_cons,miss] at decl
    have previous := old j slot decl
    cases slot <;> simpa [List.lookup_cons,miss] using previous

private theorem add_handle {i : Nat} (old : Control.Holds m s ctx env) (low : a.root < s.nextRoot) :
    Control.Holds m s {ctx with locals := (i,.handle a false)::ctx.locals} ((i,.handle .datum false)::env) := by
  intro j slot decl
  by_cases same : j = i
  · subst j; simp at decl; subst slot; exact ⟨a,by simp,low⟩
  · have miss := beq_eq_false_iff_ne.mpr same
    simp only [List.lookup_cons,miss] at decl
    have previous := old j slot decl
    cases slot <;> simpa [List.lookup_cons,miss] using previous

private theorem swap_binders {i j : Nat} (distinct : i ≠ j)
    (old : Control.Holds m s ctx ((j,y)::(i,x)::env)) :
    Control.Holds m s ctx ((i,x)::(j,y)::env) := by
  intro k slot decl
  apply old k slot
  by_cases hi : k = i <;> by_cases hj : k = j
  · exact False.elim (distinct (hi.symm.trans hj))
  · subst k; simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr hj] using decl
  · subst k; simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr hi] using decl
  · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr hi,beq_eq_false_iff_ne.mpr hj] using decl

/-- Every runtime binder of the chosen pattern realizes its checked slot in the
lexical environment. The unreached arms require no runtime bindings. -/
theorem branch_environment (rootOK : RootsOK s) (old : Control.Holds m s ctx env)
    (distinct : ids.headId ≠ ids.tailId) (ref : Option Address) (d : Datum)
    (typed : Risp.CallMachine.datumValid d = true)
    (backed : ∀ a, ref = some a → a.root < s.nextRoot) (arms : Arms) :
    let sel := choice arms ids ref d
    Control.Holds m (resume s ctx sel vs retired tail) (matchContext s ctx sel) (branchEnv env ids ref d) := by
  have base := old_context (vs := vs) (retired := retired) (tail := tail) rootOK old (choice arms ids ref d)
  cases d with
  | nil => exact base
  | bool tag b =>
    exact add_owner (ty := .bool) base (v := .boolean b) (by simp [resume,boundState,choice,selectArm,formalBlock]) .boolean
  | num tag w =>
    exact add_owner (ty := .word) base (v := .word w) (by simp [resume,boundState,choice,selectArm,formalBlock]) .word
  | sym tag n =>
    exact add_owner (ty := .symbol) base (v := .symbol n) (by simp [resume,boundState,choice,selectArm,formalBlock]) (.symbol typed)
  | cons tag h t =>
    simp only [Risp.CallMachine.datumValid,Bool.and_eq_true] at typed
    apply swap_binders distinct
    cases ref with
    | none =>
      have head := add_owner (ty := .datum) (i := ids.headId) (r := s.nextRoot) base (v := .datum h)
        (by simp [resume,boundState,choice,selectArm,formalBlock,List.lookup_cons,
                  beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self s.nextRoot))]) (.datum typed.1)
      exact add_owner (ty := .datum) head (v := .datum t)
        (by simp [resume,boundState,choice,selectArm,formalBlock]) (.datum typed.2)
    | some a =>
      have root := backed a rfl
      have head := add_handle (i := ids.headId) (a := child a false) base root
      exact add_handle (a := child a true) head root

#print axioms branch_environment
#print axioms selected_arm_typed
#print axioms child_observed
#print axioms owned_cons_children
#print axioms borrowed_cons_children
#print axioms can_retire
#print axioms owned_progress_preservation
#print axioms shared_progress_preservation
end Risp.Machine.Match
