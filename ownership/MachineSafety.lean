import CoreMachine

namespace Risp.Machine

open Risp.Cleanup (Tree count forest Partition retiredCount)
open Risp.OwnedStore (tokens valueTree)

def payload : Operand → Tree
  | .value v => valueTree v
  | .shared _ => .copy

def deferred : Task → List Tree
  | .clean q => q
  | _ => []

/-- Count the owning occurrences exactly where the operational driver keeps
them: live slots, detached operands, pending destruction queues, retired ids. -/
def currentAccount (s : State) (id : Nat) : Nat :=
  forest id (s.store.map (fun r => tokens r.2)) + forest id (s.operands.map payload) +
  forest id (s.work.flatMap deferred) + retiredCount id s.retired

def Accounted (s : State) := ∀ t, currentAccount s t = if t < s.nextToken then 1 else 0

theorem forest_append (id : Nat) (a b : List Tree) :
    forest id (a ++ b) = forest id a + forest id b := by
  induction a with
  | nil => simp [forest]
  | cons _ _ ih => simp [forest,ih,Nat.add_assoc]

private theorem cleanup_data_independent (h : Risp.Cleanup.clean s = some t) (slot held) :
    Risp.Cleanup.clean {s with slot,held} = some {t with slot,held} := by
  cases hw : s.work with
  | nil => simp [Risp.Cleanup.clean,hw] at h
  | cons n ns =>
    cases n with
    | hole | copy | pair => simp [Risp.Cleanup.clean,hw] at h ⊢; subst t; exact ⟨rfl,rfl⟩
    | atom id | cons id =>
      by_cases spent : id ∈ s.retired <;> simp [Risp.Cleanup.clean,hw,spent] at h ⊢
      subst t
      exact ⟨rfl,rfl⟩

theorem visit_ok (s : State) (pending : List Task) (queue : List Tree)
    (atClean : s.work = .clean queue :: pending) (ok : Accounted s) (someWork : queue ≠ []) :
    ∃ after, Risp.Cleanup.clean ⟨.hole,[],queue,s.retired⟩ = some after ∧
      Accounted {s with retired := after.retired, work := .clean after.work :: pending} := by
  let held := s.store.map (fun r => tokens r.2) ++ s.operands.map payload ++ pending.flatMap deferred
  let ghost : Risp.Cleanup.State := ⟨.hole,held,queue,s.retired⟩
  have ghostOK : Partition s.nextToken ghost := by
    intro t
    have balance := ok t
    simp [currentAccount,atClean,deferred,forest_append] at balance
    simp [ghost,Risp.Cleanup.total,held,count,forest_append]
    omega
  obtain ⟨done,visit⟩ := Risp.Cleanup.cleanup_progress ghostOK someWork
  refine ⟨{done with slot := .hole, held := []},cleanup_data_independent visit _ _,?_⟩
  have eq := Risp.Cleanup.cleanup_step visit
  intro t
  have post := (eq.2.2 t).trans (ghostOK t)
  simp [Risp.Cleanup.total,eq.1,eq.2.1,ghost,held,count,forest_append] at post
  simp [currentAccount,deferred,forest_append]
  omega

/-- Every actual CLEAN step preserves token accounting and the *entire* installed
store. This theorem refers to the same step function used by the evaluator. -/
theorem machine_cleanup_safe (ok : Accounted s) (atClean : s.work = Task.clean queue :: pending) :
    ∃ u, (step m).run s = .ok ((),u) ∧ Accounted u ∧ u.store = s.store := by
  obtain ⟨store,roots,tokens,activation,retired,operands,work⟩ := s
  dsimp at atClean
  subst work
  cases queue with
  | nil =>
    refine ⟨_,rfl,?_,rfl⟩
    intro t
    simpa [currentAccount,deferred] using ok t
  | cons w q =>
    obtain ⟨after,visit,post⟩ := visit_ok _ pending (w::q) rfl ok (by simp)
    refine ⟨_,?_,post,rfl⟩
    dsimp at visit
    simp only [step,transition,perform,StateT.run,StateT.bind,bind,pure,
      get,getThe,set,MonadStateOf.get,StateT.get,StateT.set,Except.bind,Except.pure,visit]
    rfl

theorem forest_reverse (t : Nat) (xs : List Tree) :
    forest t xs.reverse = forest t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [forest,forest_append,ih,Nat.add_comm]

private theorem actual_parts (id : Nat) (a : Risp.Host.Actual) :
    count id (tokens (hostBacking a).2) + count id (payload (hostOperand a)) = Risp.Host.ownedCount id a := by
  cases a with
  | mk root ty back arg =>
    cases back <;> cases arg <;>
      simp [hostBacking,hostOperand,payload,Risp.Host.ownedCount,Risp.OwnedStore.pack_tokens,
        Risp.OwnedStore.tokens,count]

private theorem actual_forest (id : Nat) (xs : List Risp.Host.Actual) :
    forest id ((xs.map hostBacking).map (fun r => tokens r.2)) +
    forest id ((xs.map hostOperand).map payload) = (xs.map (Risp.Host.ownedCount id)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,forest,List.sum_cons]
    have one := actual_parts id a
    omega

private theorem empty_flatMap (xs : List α) : xs.flatMap (fun _ => ([] : List Tree)) = [] := by
  induction xs with
  | nil => rfl
  | cons h rest ih => simp [ih]

/-- Every interface-accepted request enters the real machine with a distinct
root for each host actual and exactly one owning occurrence of every decoded
datum id. The reversed argument stack preserves the accounting. -/
theorem initial_safe (ok : initial m label inputs = .ok s) :
    (s.store.map Prod.fst) = List.range' 0 inputs.length ∧ Accounted s := by
  simp only [initial] at ok
  split at ok
  next sig args checked =>
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst s
    obtain ⟨roots,account⟩ := Risp.Host.request_ownership checked
    constructor
    · simpa [List.map_map,Function.comp_def,hostBacking] using roots
    · intro t
      change forest t ((args.map hostBacking).map (fun p => tokens p.2)) +
        forest t ((args.reverse.map hostOperand).map payload) + _ + _ = _
      have rev : (args.reverse.map hostOperand).map payload = ((args.map hostOperand).map payload).reverse := by
        simp only [List.map_reverse]
      rw [rev,forest_reverse,actual_forest]
      simpa [deferred,retiredCount,forest,List.flatMap_append,List.flatMap_map,Function.comp_def,empty_flatMap]
        using (account t)
  next => contradiction

open Risp.OwnedStore (Cell pack unpack atPath replace)

private theorem without_absent {id : Nat} {slots : List (Nat × Cell)} (missing : id ∉ slots.map Prod.fst) :
    withoutRoot id slots = slots := by
  apply List.filter_eq_self.mpr
  intro row mem
  have h : row.1 ≠ id := fun same => missing (same ▸ List.mem_map_of_mem mem)
  simp [h]

private theorem removedRoot {id : Nat} (slots : List (Nat × Cell)) (unique : (slots.map Prod.fst).Nodup)
    (found : slots.lookup id = some v) (t : Nat) :
    forest t ((withoutRoot id slots).map (fun p => tokens p.2)) + count t (tokens v) =
      forest t (slots.map (fun p => tokens p.2)) := by
  induction slots with
  | nil => contradiction
  | cons r rs ih =>
    rcases r with ⟨k,c⟩
    simp only [List.map_cons,List.nodup_cons] at unique
    by_cases same : k = id
    · subst k
      have target : c = v := by simpa using found
      subst c
      have keeps : rs.filter (fun row => row.1 != id) = rs := without_absent unique.1
      simp [withoutRoot,keeps,forest,Nat.add_comm]
    · have neq : (id == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      have rest : rs.lookup id = some v := by simpa [List.lookup_cons,neq] using found
      have part := ih unique.2 rest
      unfold withoutRoot at part
      simp [withoutRoot,same,forest]
      omega

def exchanged (s : State) (id : Nat) (out old : Cell) (stack : List Operand) (tail : List Task) : State :=
  {s with store := (id,out)::withoutRoot id s.store, operands := .value .unit :: stack,
          work := .clean [tokens old] :: tail}

private theorem assign_run {id : Nat}
    (work : s.work = .set (.assign ⟨id,fields,[]⟩) :: tail)
    (stack : s.operands = .value rhs :: vs) (found : s.store.lookup id = some c)
    (install : replace c (pack rhs) fields = some (out,old)) :
    transition m s = .ok (exchanged s id out old vs tail) := by
  simp [transition,perform,work,stack,cell,update,wordValue,pop,push,schedule,
    get,getThe,modify,modifyGet,MonadStateOf.get,MonadStateOf.modifyGet,StateT.get,StateT.modifyGet,
    StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure,found,install,
    exchanged,withoutRoot]

private theorem replace_run {id : Nat}
    (work : s.work = .set (.replace ⟨id,fields,[]⟩) :: tail)
    (stack : s.operands = .value rhs :: vs) (found : s.store.lookup id = some c)
    (install : replace c (pack rhs) fields = some (out,old)) (readable : unpack old = some v) :
    transition m s = .ok (exchanged s id out old vs tail) := by
  have path := (Risp.OwnedStore.replaced_path install).1
  simp [transition,perform,work,stack,cell,update,wordValue,pop,push,schedule,dereference,
    get,getThe,modify,modifyGet,MonadStateOf.get,MonadStateOf.modifyGet,StateT.get,StateT.modifyGet,
    StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure,found,install,
    path,readable,exchanged,withoutRoot]

private theorem installed_accounted {id : Nat} (ok : Accounted s) (unique : (s.store.map Prod.fst).Nodup)
    (stack : s.operands = .value rhs :: vs) (work : ∃ dst, s.work = .set dst :: tail)
    (found : s.store.lookup id = some c) (install : replace c (pack rhs) fields = some (out,old)) :
    Accounted (exchanged s id out old vs tail) := by
  obtain ⟨dst,hw⟩ := work
  intro t
  have before := ok t
  have roots := removedRoot s.store unique found t
  have swapped := Risp.OwnedStore.exchange_tokens install t
  rw [Risp.OwnedStore.pack_tokens] at swapped
  change _ = if t < s.nextToken then 1 else 0
  rw [←before]
  simp [currentAccount,hw,stack,payload,deferred,forest,exchanged,valueTree,count]
  omega

/-- A checked place supplies a root and a projected exchange. The actual driver
installs the detached right operand before queuing ANY destruction of its former
contents. Assignment permits a hole; replace/write require a complete old cell. -/
theorem machine_exchange_safe {id : Nat} (ok : Accounted s) (unique : (s.store.map Prod.fst).Nodup)
    (stack : s.operands = .value rhs :: vs) (found : s.store.lookup id = some c)
    (selected : atPath c fields = some old)
    (operation : s.work = .set (.assign ⟨id,fields,[]⟩) :: tail ∨
                 s.work = .set (.replace ⟨id,fields,[]⟩) :: tail ∧ ∃ v, unpack old = some v) :
    ∃ u out, transition m s = .ok u ∧ Accounted u ∧ u.store.lookup id = some out ∧
       atPath out fields = some (pack rhs) ∧ u.work = .clean [tokens old] :: tail := by
  obtain ⟨out,installed⟩ := Risp.OwnedStore.replace_defined selected (pack rhs)
  refine ⟨exchanged s id out old vs tail,out,?_,?_,by simp [exchanged],
    (Risp.OwnedStore.replaced_path installed).2,rfl⟩
  · rcases operation with assign | ⟨replace,_,read⟩
    · exact assign_run assign stack found installed
    · exact replace_run replace stack found installed read
  · apply installed_accounted ok unique stack _ found installed
    rcases operation with assign | ⟨replace,_⟩
    · exact ⟨_,assign⟩
    · exact ⟨_,replace⟩

private theorem unpacked_tokens {c : Cell} (h : unpack c = some v) : tokens c = valueTree v := by
  induction c generalizing v with
  | hole => contradiction
  | value => cases h; rfl
  | pair l r il ir =>
    cases hl : unpack l with
    | none => simp [unpack,hl] at h
    | some lv =>
      cases hr : unpack r with
      | none => simp [unpack,hl,hr] at h
      | some rv =>
        simp [unpack,hl,hr] at h
        subst v
        simp [tokens,valueTree,il hl,ir hr]

private theorem copy_empty (typed : Risp.CallMachine.Typed g v ty) (cp : ty.copyable bs = true) (t : Nat) :
    count t (valueTree v) = 0 := by
  induction typed with
  | pair l r il ir =>
    simp only [Risp.Core.Ty.copyable,Bool.and_eq_true] at cp
    simp [valueTree,count,il cp.1,ir cp.2]
  | datum => contradiction
  | _ => rfl

theorem read_copy
    (work : s.work = .eval ctx (.node (.owner p true) written .nil) :: tail)
    (binding : ctx.locals.lookup p.root = some (.owner root)) (found : s.store.lookup root = some c)
    (path : atPath c p.fields = some old) (read : unpack old = some v) :
    transition m s = .ok {s with operands := .value v :: s.operands,work := tail} := by
  simp [transition,perform,evaluate,termsOf,work,owner,dereference,cell,push,binding,found,path,read,
    get,getThe,modify,modifyGet,MonadStateOf.get,MonadStateOf.modifyGet,StateT.get,StateT.modifyGet,
    StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]

private theorem read_move
    (work : s.work = .eval ctx (.node (.owner p false) written .nil) :: tail)
    (binding : ctx.locals.lookup p.root = some (.owner root)) (found : s.store.lookup root = some c)
    (path : atPath c p.fields = some old) (read : unpack old = some v)
    (take : replace c .hole p.fields = some (out,old)) :
    transition m s = .ok {s with
      operands := .value v :: s.operands,work := tail,store := (root,out) :: withoutRoot root s.store} := by
  simp [transition,perform,evaluate,termsOf,work,owner,dereference,cell,push,update,binding,found,path,
    read,take,withoutRoot,get,getThe,modify,modifyGet,MonadStateOf.get,MonadStateOf.modifyGet,StateT.get,
    StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]

/-- Owner evaluation preserves each token across the actual heap and stack.
Copying is witnessed at the selected ground type. Moving leaves a typed hole
even when the read selected a nested owner field. -/
theorem machine_owner_safe (ok : Accounted s) (unique : (s.store.map Prod.fst).Nodup)
    (work : s.work = .eval ctx (.node (.owner p cp) written .nil) :: tail)
    (binding : ctx.locals.lookup p.root = some (.owner root)) (found : s.store.lookup root = some c)
    (shape : Risp.OwnedStore.Shaped m.program.globals c rootTy)
    (selected : Risp.Core.select rootTy p.fields = some ty)
    (initialized : Risp.OwnedStore.FullyPresent c p.fields ty)
    (canCopy : cp = true → ty.copyable [] = true) :
    ∃ u v, transition m s = .ok u ∧ Risp.CallMachine.Typed m.program.globals v ty ∧ Accounted u ∧
      u.operands = .value v :: s.operands ∧
      (cp = true → u.store = s.store) ∧
      (cp = false → ∃ out, u.store.lookup root = some out ∧ Risp.OwnedStore.Shaped m.program.globals out rootTy ∧
                           atPath out p.fields = some .hole) := by
  obtain ⟨old,v,path,read,typed⟩ := Risp.OwnedStore.complete_access shape selected initialized
  cases cp with
  | true =>
    refine ⟨_,v,read_copy work binding found path read,typed,?_,rfl,fun _ => rfl,by simp⟩
    intro t
    change _ = if t < s.nextToken then 1 else 0
    rw [←ok t]
    simp [currentAccount,work,deferred,forest,payload,copy_empty typed (canCopy rfl)]
  | false =>
    obtain ⟨out,take⟩ := Risp.OwnedStore.replace_defined path .hole
    refine ⟨_,v,read_move work binding found path read take,typed,?_,rfl,by simp,?_⟩
    · intro t
      change _ = if t < s.nextToken then 1 else 0
      rw [←ok t]
      have remove := removedRoot s.store unique found t
      have exchange := Risp.OwnedStore.exchange_tokens take t
      simp [unpacked_tokens read,tokens,count] at exchange
      simp [currentAccount,work,deferred,forest,payload]
      omega
    · intro _
      exact ⟨out,by simp,(Risp.OwnedStore.replace_typed shape selected .hole take).1,
        (Risp.OwnedStore.replaced_path take).2⟩

private theorem lookup_without (slots : List (Nat × Cell)) {id other : Nat} (different : id ≠ other) :
    (withoutRoot id slots).lookup other = slots.lookup other := by
  induction slots with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨key,v⟩
    by_cases gone : key = id
    · subst key
      have miss : (other == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm different)
      simpa [withoutRoot,List.lookup_cons,miss] using ih
    · simp only [withoutRoot] at ih ⊢
      simp [gone,List.lookup_cons,ih]

theorem detach_preserves (slots : List (Nat × Cell)) (unique : (slots.map Prod.fst).Nodup)
    (roots : List Nat) (distinct : roots.Nodup) (backed : ∀ r ∈ roots, ∃ c, slots.lookup r = some c) :
    ∃ live queue, detachRoots slots roots = some (live,queue) ∧ (live.map Prod.fst).Nodup ∧
      (∀ r, live.lookup r = if r ∈ roots then none else slots.lookup r) ∧
      (∀ t, forest t (live.map (fun p => tokens p.2)) + forest t queue =
            forest t (slots.map (fun p => tokens p.2))) := by
  induction roots generalizing slots with
  | nil => exact ⟨slots,[],rfl,unique,by simp,by simp [forest]⟩
  | cons id rest ih =>
    obtain ⟨old,found⟩ := backed id List.mem_cons_self
    have parts := List.nodup_cons.mp distinct
    have slim : ((withoutRoot id slots).map Prod.fst).Nodup :=
      (List.Sublist.map Prod.fst List.filter_sublist).nodup unique
    obtain ⟨live,queue,detach,nodup,kept,counts⟩ := ih (withoutRoot id slots) slim parts.2 (by
      intro r inRest
      have diff : id ≠ r := fun same => parts.1 (same.symm ▸ inRest)
      rw [lookup_without _ diff]
      exact backed r (List.mem_cons_of_mem _ inRest))
    refine ⟨live,tokens old::queue,by simp [detachRoots,found,detach],nodup,?_,?_⟩
    · intro r
      rw [kept]
      by_cases inRest : r ∈ rest
      · simp [inRest]
      · by_cases same : r = id
        · subst r
          simp [inRest]
          intro k v mem same
          subst k
          simp [withoutRoot] at mem
        · simp [inRest,same,lookup_without _ (Ne.symm same)]
    · intro t
      have transferred := removedRoot slots unique found t
      have remaining := counts t
      simp only [forest]
      omega

/-- The concrete leave instruction detaches every scope root, leaves all
other cells unchanged, and transfers the removed subtrees to its cleanup queue
in one transition. No destructor has run in that transition. -/
theorem machine_leave_safe (ok : Accounted s) (unique : (s.store.map Prod.fst).Nodup)
    (work : s.work = .leave roots :: tail) (distinct : roots.Nodup)
    (backed : ∀ r ∈ roots, ∃ c, s.store.lookup r = some c) :
    ∃ u q, transition m s = .ok u ∧ Accounted u ∧ u.retired = s.retired ∧
       u.work = .clean q :: tail ∧ (u.store.map Prod.fst).Nodup ∧
       ∀ r, u.store.lookup r = if r ∈ roots then none else s.store.lookup r := by
  obtain ⟨live,q,detach,nodup,kept,counts⟩ := detach_preserves s.store unique roots distinct backed
  let u : State := {s with store := live,work := .clean q :: tail}
  refine ⟨u,q,?_,?_,rfl,rfl,nodup,kept⟩
  · simp [u,transition,perform,work,detach,get,getThe,set,MonadStateOf.get,MonadStateOf.set,
      StateT.get,StateT.set,StateT.run,StateT.bind,bind,pure,Except.bind,Except.pure]
  · intro t
    change _ = if t < s.nextToken then 1 else 0
    rw [←ok t]
    simp [currentAccount,u,work,deferred,forest_append]
    have h := counts t
    omega

def Address.place (a : Address) : Risp.Flow.Place := ⟨a.root,a.fields⟩

/-- A pin's denotation includes its actual root and pair projection, followed
by borrowed datum child selectors. Inspecting a descriptor owns no resource. -/
def observed (slots : List (Nat × Cell)) (a : Address) : Option Risp.CallMachine.Value := do
  let c ← slots.lookup a.root
  let slot ← atPath c a.fields
  let value ← unpack slot
  if a.children.isEmpty then return value
  let .datum d := value | none
  return .datum (← descend d a.children)

theorem unrelated_path (installed : replace c v p = some (out,old))
    (apart : ¬ (p <+: q ∨ q <+: p)) : atPath out q = atPath c q := by
  induction p generalizing q c out old with
  | nil => simp at apart
  | cons dir xs ih =>
    cases q with
    | nil => simp at apart
    | cons face ys =>
      cases c with
      | hole | value => simp [replace] at installed
      | pair l r =>
        have same : dir = face → ¬ (xs <+: ys ∨ ys <+: xs) := by
          intro eq
          subst face
          simpa only [List.prefix_cons_inj] using apart
        cases dir
        · cases hr : replace l v xs with
          | none => simp [replace,hr] at installed
          | some pair =>
            obtain ⟨sub,old'⟩ := pair
            simp [replace,hr] at installed
            rcases installed with ⟨rfl,rfl⟩
            cases face
            · simpa only [atPath, Bool.false_eq_true, if_false, if_true] using ih (q := ys) hr (same rfl)
            · rfl
        · cases hr : replace r v xs with
          | none => simp [replace,hr] at installed
          | some pair =>
            obtain ⟨sub,old'⟩ := pair
            simp [replace,hr] at installed
            rcases installed with ⟨rfl,rfl⟩
            cases face
            · rfl
            · simpa only [atPath, Bool.false_eq_true, if_false, if_true] using ih (q := ys) hr (same rfl)

/-- The driver may update a distinct root or a sibling field, including a
partially moved pair. Every descriptor whose footprint is disjoint continues
to denote exactly the same value, even below a nested borrowed datum match. -/
theorem machine_pinned_target {s : State} {id : Nat} (found : s.store.lookup id = some c)
    (install : replace c incoming fields = some (out,old))
    (writer : Risp.Flow.Within ⟨id,fields⟩ writeFoot) (pin : Risp.Flow.Within a.place pinFoot)
    (permission : ¬ Risp.Flow.Overlap writeFoot pinFoot) :
    observed ((id,out)::withoutRoot id s.store) a = observed s.store a := by
  have apart : ¬ Risp.Flow.Overlap ⟨id,fields⟩ a.place :=
    fun over => permission (Risp.Flow.footprint_overlap writer pin over)
  by_cases same : a.root = id
  · have paths : ¬ (fields <+: a.fields ∨ a.fields <+: fields) := by
      rintro (h|h)
      · exact apart (.inr ⟨same,h⟩)
      · exact apart (.inl ⟨same.symm,h⟩)
    simp [observed,same,found,unrelated_path install paths]
  · have diff : (a.root == id) = false := beq_eq_false_iff_ne.mpr same
    simp [observed,List.lookup_cons,diff,lookup_without _ (Ne.symm same)]

/-- A running activation checking a generic owner's copy annotation can use
the same concrete transition. Instantiating a declared Copy parameter with a
pair preserves the zero-token property of copies. -/
theorem ground_copy_permission {ty : Risp.Core.Ty} {bounds : Risp.Core.Bounds} {ctx : Context} (annot : cp = ty.copyable bounds)
    (actuals : ∀ x, bounds.lookup x = some true →
      Risp.Core.Copy [] ((ctx.substitution.lookup x).getD (.var x))) :
    cp = true → (ty.subst ctx.substitution).copyable [] = true := by
  intro copies
  have constraint := (Risp.Core.copy_iff bounds ty).1 (annot ▸ copies)
  exact (Risp.Core.copy_iff [] _).2 (Risp.Core.copy_substitution constraint actuals)

/-- On a reached node of the independently checked body graph, coverage of the
selected ground leaves and faithful projection into the actual root discharge
the concrete machine read's initialization premise. -/
theorem machine_initialized {cert : Risp.Core.Graph.FlowProof} {node : Fin cert.graph.nodes}
    {start abstract : Risp.Flow.Store (Fin cert.graph.leaves) Unit}
    (entry : Risp.Flow.Present (fun i => cert.graph.memory.initialized i = true) start)
    (reach : Risp.Flow.Reach (cert.graph.memory.graph cert.known) cert.graph.memory.entry start node abstract)
    (cover : ∀ suffix ∈ Risp.OwnedStore.leafPaths ty, ∃ i, cert.known node i = true ∧
      (abstract i = some () → ((atPath c (fields ++ suffix)).bind unpack).isSome)) :
    Risp.OwnedStore.FullyPresent c fields ty := by
  have guaranteed := (Risp.Core.Graph.safe_memory_prefix cert entry reach).1
  intro suffix mem
  obtain ⟨i,known,faithful⟩ := cover suffix mem
  obtain ⟨⟨⟩,present⟩ := guaranteed i known
  exact faithful present

/-- Replay of concrete transitions is deterministic. A returning run has a
finite path to a final state of the exact checked module, independent of its
runtime procedure budget. -/
inductive Execution (m : Risp.Core.Module) : State → State → Prop where
  | stop : Execution m s s
  | more : (step m).run s = .ok ((),t) → Execution m t u → Execution m s u

theorem run_sound (fuel : Nat) (s : State) (h : run m fuel s = .ok v) :
    ∃ u, Execution m s u ∧ returned u = some v := by
  induction fuel generalizing s with
  | zero =>
    cases done : returned s with
    | none => simp [run,done] at h
    | some w => simp [run,done] at h; exact ⟨s,.stop,h ▸ done⟩
  | succ n ih =>
    cases done : returned s with
    | some w => simp [run,done,pure,Except.pure] at h; exact ⟨s,.stop,h ▸ done⟩
    | none =>
      cases st : (step m).run s with
      | error err => simp [run,done,st,bind,Except.bind] at h
      | ok after =>
        obtain ⟨⟨⟩,t⟩ := after
        obtain ⟨u,path,final⟩ := ih t (by simpa [run,done,st,bind,Except.bind] using h)
        exact ⟨u,.more st path,final⟩

#print axioms machine_cleanup_safe
#print axioms run_sound
#print axioms initial_safe
#print axioms machine_exchange_safe
#print axioms machine_owner_safe
#print axioms machine_leave_safe
#print axioms machine_pinned_target
#print axioms machine_initialized
#print axioms ground_copy_permission

end Risp.Machine
