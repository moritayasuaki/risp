import CompilerDatum
import MachineFrames

namespace Risp.Compiler.Invocation
open Risp.Core (Module Definition Formal Ty)
open Risp.Host (Input Actual)
open Risp.CallMachine (Value Label)
open Risp.Machine (State Task Context Operand Local formalBlock calleeState transition detachRoots)
open Risp.Machine.Canonical (Path)
open Risp.OwnedStore (Cell pack tokens)

def input : (k : Scalar) → k.payload → Input
  | .unit,_ => .unit | .bit,b => .boolean b | .word,n => .word n | .symbol,s => .symbol s

structure Arg where
  binder : Nat
  kind : Scalar
  mutable : Bool
  val : kind.payload
  valid : (input kind val).valid = true

def Arg.formal (a : Arg) : Formal :=
  ⟨a.binder,if a.mutable then .mutOwner else .owned,a.kind.ty⟩
def Arg.value (a : Arg) := a.kind.value a.val
def Arg.actual (a : Arg) := input a.kind a.val
def Arg.op (a : Arg) := Operand.value a.value

def Scalar.defaultValue : (k : Scalar) → k.payload
  | .unit => () | .bit => false | .word => 0 | .symbol => ""

def valuation (xs : List Arg) (k : Scalar) (i : Nat) : k.payload :=
  match xs[i]? with
  | some a => if h : a.kind = k then h ▸ a.val else Scalar.defaultValue k
  | none => Scalar.defaultValue k

private def hostRows : Nat → List Arg → List Actual
  | _,[] => []
  | root,a::xs => ⟨root,a.kind.ty,some a.value,.val a.value⟩ :: hostRows (root+1) xs
private def slots : Nat → List Arg → List (Nat × Cell)
  | _,[] => []
  | root,a::xs => (root,.value a.value) :: slots (root+1) xs
private def bindings : Nat → List Arg → List (Nat × Local)
  | _,[] => []
  | root,a::xs => (a.binder,.owner root) :: bindings (root+1) xs

private theorem facts (a : Arg) (root token : Nat) :
    a.actual.type = a.kind.ty ∧ a.actual.size = 0 ∧
    Risp.Host.pass root token a.formal.mode a.actual =
      ⟨root,a.kind.ty,some a.value,.val a.value⟩ ∧
    pack a.value = .value a.value ∧ tokens (.value a.value) = .copy := by
  rcases a with ⟨id,k,mu,v,ok⟩
  cases k <;> cases mu <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem decoded (xs : List Arg) (start token : Nat) :
    Risp.Host.decodeArgs start token (xs.map Arg.formal) (xs.map Arg.actual) = some (hostRows start xs) := by
  induction xs generalizing start token with
  | nil => rfl
  | cons a xs ih =>
    have valid : a.actual.valid = true := a.valid
    have ty : a.formal.ty = a.actual.type := (facts a start token).1.symm
    simp [Risp.Host.decodeArgs,valid,ty,guard,ih,(facts a start token).2.1,
      (facts a start token).2.2.1,hostRows]

private theorem mapped_rows (xs : List Arg) (start : Nat) :
    (hostRows start xs).length = xs.length ∧
    (hostRows start xs).map Risp.Machine.hostBacking = slots start xs ∧
    (hostRows start xs).map Risp.Machine.hostOperand = xs.map Arg.op ∧
    (hostRows start xs).map Actual.root = (slots start xs).map Prod.fst ∧
    (slots start xs).map Prod.fst = List.range' start xs.length ∧
    (bindings start xs).map Prod.fst = xs.map Arg.binder := by
  induction xs generalizing start with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨n,b,o,keys,ranges,names⟩ := ih (start+1)
    simp [hostRows,slots,bindings,n,b,o,keys,ranges,names,Risp.Machine.hostBacking,
      Risp.Machine.hostOperand,(facts a start 0).2.2.2.1,Arg.op,List.range']

private theorem width_zero (xs : List Arg) : Risp.Host.width (xs.map Arg.actual) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Risp.Host.width,(facts a 0 0).2.1,ih]

private theorem actual_block (xs : List Arg) (start : Nat) :
    formalBlock start ((xs.map Arg.binder).zip (xs.map Arg.op)) =
      ⟨start+xs.length,bindings start xs,slots start xs⟩ := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    simp [Arg.op,formalBlock,slots,bindings,ih,(facts a start 0).2.2.2.1,Nat.add_right_comm,Nat.add_assoc]

private theorem signature (xs : List Arg) (ty : Ty) (rt : ty.subst [] = ty) :
    (Risp.Core.Sig.mk [] (xs.map Arg.formal) ty).instantiate [] [] =
      some ⟨[],xs.map Arg.formal,ty⟩ := by
  have ps : (xs.map Arg.formal).map (fun p => {p with ty := p.ty.subst []}) = xs.map Arg.formal := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rcases a with ⟨id,t,mu,v,ok⟩; cases t <;> simp [Arg.formal,Scalar.ty,Ty.subst,ih]
  simp [Risp.Core.Sig.instantiate,guard,ps,rt]

private def startState (name : String) (xs : List Arg) : State :=
  {store := slots 0 xs,nextRoot := xs.length,operands := (xs.map Arg.op).reverse,
   work := (xs.map fun _ => Task.charge .hostActual) ++
     [.dispatch (some ⟨name,[]⟩) xs.length,.leave ((slots 0 xs).map Prod.fst).reverse]}

private theorem initial_state (m : Module) (xs : List Arg) (ty : Ty) (d : Definition)
    (ground : ty.subst [] = ty) (ret : Risp.Host.portable ty = true)
    (found : m.defs.find? (·.label == d.label) = some d)
    (publicName : Risp.LastUse.Front.identifier d.label = true)
    (typing : d.sig = ⟨[],xs.map Arg.formal,ty⟩) :
    Risp.Machine.initial m ⟨d.label,[]⟩ (xs.map Arg.actual) = .ok (startState d.label xs) := by
  have inDefs := List.mem_of_find?_eq_some found
  have pub : d.label ∈ ((m.defs.map Definition.label).filter Risp.LastUse.Front.identifier) :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem inDefs,publicName⟩
  have dispatch : (Label.mk d.label []).signature m.program.globals = some d.sig := by
    simp [Label.signature,Risp.Core.Module.program,found,typing,signature xs ty ground]
  have dec : Risp.Host.decodeRequest m.program.globals ((m.defs.map Definition.label).filter Risp.LastUse.Front.identifier)
      ⟨d.label,[]⟩ (xs.map Arg.actual) = some (d.sig,hostRows 0 xs) := by
    simp [Risp.Host.decodeRequest,pub,guard,dispatch,typing,ret,decoded]
  obtain ⟨n,cells,vals,keys,_,_⟩ := mapped_rows xs 0
  simp [Risp.Machine.initial,dec,pure,Except.pure,startState,n,cells,vals,keys,
    width_zero,List.map_reverse,List.map_map,Function.comp_def]

private theorem lookup_mem_nodup {x : Nat} {v : α} {ls : List (Nat × α)}
    (nodup : (ls.map Prod.fst).Nodup) (inside : (x,v) ∈ ls) : ls.lookup x = some v := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    obtain ⟨j,w⟩ := a
    simp only [List.map_cons,List.nodup_cons] at nodup
    rcases List.mem_cons.mp inside with eq | tail
    · cases eq; simp
    · have miss : j ≠ x := fun h => nodup.1 (h ▸ List.mem_map_of_mem tail)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm miss),ih nodup.2 tail]

private theorem positions (xs : List Arg) (start i : Nat) (get : xs[i]? = some a) :
    (a.binder,Local.owner (start+i)) ∈ bindings start xs ∧
    (start+i,Cell.value a.value) ∈ slots start xs := by
  induction xs generalizing i start with
  | nil => simp at get
  | cons x xs ih =>
    cases i with
    | zero => simp at get; subst a; simp [bindings,slots]
    | succ i =>
      obtain ⟨loc,cell⟩ := ih (start+1) i (by simpa using get)
      simpa [bindings,slots,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        And.intro (List.mem_cons_of_mem (x.binder,Local.owner start) loc)
          (List.mem_cons_of_mem (start,Cell.value x.value) cell)

private def stateFor (xs : List Arg) : State :=
  {store := (slots xs.length xs).reverse ++ slots 0 xs, nextRoot := xs.length+xs.length,nextActivation := 2}
private def ctxFor (xs : List Arg) : Context := ⟨(bindings xs.length xs).reverse,[],1⟩
private def calleeKeys (xs : List Arg) := (slots xs.length xs).reverse.map Prod.fst
private def callerKeys (xs : List Arg) := ((slots 0 xs).map Prod.fst).reverse
private def frame (s : State) (todo : List Task) (args : List Operand) := {s with work := todo,operands := args}

private theorem join (a : Path m s t) (b : Path m t u) : Path m s u := by
  induction a with
  | refl => exact b
  | next step _ ih => exact .next step (ih b)

private theorem actuals_path (m : Module) (s : State) (xs : List Arg) (tail : List Task) :
    Path m {s with work := xs.map (fun _ => .charge .hostActual) ++ tail} {s with work := tail} := by
  induction xs with
  | nil => exact .refl
  | cons a xs ih =>
    exact .next (t := {s with work := .hostActual :: xs.map (fun _ => .charge .hostActual) ++ tail}) rfl
      (.next rfl ih)

private theorem entered (m : Module) (xs : List Arg) (d : Definition)
    (found : m.defs.find? (·.label == d.label) = some d)
    (typing : d.sig = ⟨[],xs.map Arg.formal,result⟩) :
    Path m (startState d.label xs)
      (frame (stateFor xs) [.eval (ctxFor xs) d.body,.leave (calleeKeys xs),.leave (callerKeys xs)] []) := by
  let target : Label := ⟨d.label,[]⟩
  let tail := [Task.leave (callerKeys xs)]
  let start := startState d.label xs
  let mid := {start with work := .dispatch (some target) xs.length :: tail}
  have prefix_ : Path m start mid := actuals_path m start xs _
  have step : transition m mid = .ok (calleeState mid d target (xs.map Arg.op) [] tail) :=
    Risp.Machine.dispatch_direct (by simp [mid]) (by simp [mid,start,startState]) found (by simp [typing]) (by simp [typing,target])
  have ids : (xs.map Arg.formal).map Formal.id = xs.map Arg.binder := by simp [List.map_map,Arg.formal,Function.comp_def]
  have shape : calleeState mid d target (xs.map Arg.op) [] tail =
      frame (stateFor xs) [.charge (.eval (ctxFor xs) d.body),.leave (calleeKeys xs),.leave (callerKeys xs)] [] := by
    simp [calleeState,mid,start,startState,target,tail,typing,ids,actual_block,frame,stateFor,ctxFor,calleeKeys,callerKeys]
  rw [shape] at step
  exact join prefix_ (.next step (.next rfl .refl))

private theorem keys (xs : List Arg) : ((stateFor xs).store.map Prod.fst).Nodup := by
  have newer := (mapped_rows xs xs.length).2.2.2.2.1
  have older := (mapped_rows xs 0).2.2.2.2.1
  simp only [stateFor,List.map_append,List.map_reverse,newer,older,List.nodup_append]
  refine ⟨(List.reverse_perm _).symm.nodup (List.nodup_range' 1),List.nodup_range' 1,?_⟩
  intro a ha b hb
  have bound := (List.mem_range'_1.mp (List.mem_reverse.mp ha)).1
  have earlier := (List.mem_range'_1.mp hb).2
  omega

private theorem scalar_injective (a b : Scalar) (h : a.ty = b.ty) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem ready_from_uses (e : Rust k) (h : ∀ i t, (i,t) ∈ e.uses →
    ∃ r, ctx.locals.lookup i = some (.owner r) ∧ s.store.lookup r = some (.value (t.value (vals t i)))) :
    e.ready ctx s vals := by
  induction e with
  | unit | bit | word | symbol => trivial
  | «variable» k i => exact h i k (by simp [Rust.uses])
  | isZero x ih => exact ih h
  | add32 a b ia ib | symEq a b ia ib =>
    exact ⟨ia (fun i t mem => h i t (List.mem_append_left _ mem)),ib (fun i t mem => h i t (List.mem_append_right _ mem))⟩
  | branch c a b ic ia ib =>
    simp only [Rust.ready]
    exact ⟨ic (fun i t mem => h i t (List.mem_append_left _ (List.mem_append_left _ mem))),
      ia (fun i t mem => h i t (List.mem_append_left _ (List.mem_append_right _ mem))),
      ib (fun i t mem => h i t (List.mem_append_right _ mem))⟩

private theorem argument_at_call (d : Definition) (xs : List Arg) (params : d.sig.params = xs.map Arg.formal)
    (unique : (d.sig.params.map Formal.id).Nodup) (id : Nat) (t : Scalar) (alignedAt : aligned d (id,t) = true) :
    ∃ root, (ctxFor xs).locals.lookup id = some (.owner root) ∧
      (stateFor xs).store.lookup root = some (.value (t.value (valuation xs t (argNames d id)))) := by
  let i := argNames d id
  have lookup : ((xs[i]?).map Arg.formal).any (fun p => p.id == id && p.ty == t.ty) = true := by
    simpa [aligned,params,List.getElem?_map,i] using alignedAt
  cases atArg : xs[i]? with
  | none => simp [atArg] at lookup
  | some a =>
    have ident : a.binder = id ∧ a.kind.ty = t.ty := by simpa [atArg,Arg.formal] using lookup
    obtain ⟨rfl,rfl⟩ := And.intro ident.1 (scalar_injective _ _ ident.2)
    obtain ⟨localRow,cellRow⟩ := positions xs xs.length i atArg
    refine ⟨xs.length+i,?_,?_⟩
    · apply lookup_mem_nodup
      · have distinct : (xs.map Arg.binder).Nodup := by
          simpa [params,List.map_map,Function.comp_def,Arg.formal] using unique
        simpa [ctxFor,List.map_reverse,(mapped_rows xs xs.length).2.2.2.2.2] using
          (List.reverse_perm _).symm.nodup distinct
      · exact List.mem_reverse.mpr localRow
    · change (stateFor xs).store.lookup _ = some (.value (a.kind.value (valuation xs a.kind i)))
      simp only [valuation,atArg]
      exact lookup_mem_nodup (keys xs) (List.mem_append_left _ (List.mem_reverse.mpr cellRow))


private theorem ready_at_call (b : Body d) (xs : List Arg) (params : d.sig.params = xs.map Arg.formal) :
    b.tree.ready (ctxFor xs) (stateFor xs) (fun k id => valuation xs k (argNames d id)) :=
  ready_from_uses _ fun id t uses => argument_at_call d xs params b.distinct id t (List.all_eq_true.mp b.bound (id,t) uses)

private def CopySlots (slots : List (Nat × Cell)) := ∀ row ∈ slots, tokens row.2 = .copy

private theorem copy_slots (xs : List Arg) (start : Nat) : CopySlots (slots start xs) := by
  intro row mem
  induction xs generalizing start with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (facts a start 0).2.2.2.2
    · exact ih _ tail

private theorem already_copied (xs : List Arg) : CopySlots (stateFor xs).store := by
  intro row inside
  rcases List.mem_append.mp inside with newer | older
  · exact copy_slots xs _ _ (List.mem_reverse.mp newer)
  · exact copy_slots xs _ _ older

private theorem lookup_row {r : Nat} (ls : List (Nat × α)) (hit : ls.lookup r = some c) : (r,c) ∈ ls := by
  induction ls with
  | nil => simp at hit
  | cons a ls ih =>
    obtain ⟨key,value⟩ := a
    by_cases h : r = key
    · subst r; simp at hit; cases hit; simp
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr h] using hit))

private theorem detach_copies {ls : List (Nat × Cell)} (copies : CopySlots ls)
    (outcome : detachRoots ls rs = some (live,q)) : CopySlots live ∧ ∀ t ∈ q, t = .copy := by
  induction rs generalizing ls live q with
  | nil =>
    simp [detachRoots] at outcome
    obtain ⟨rfl,rfl⟩ := outcome
    exact ⟨copies,by simp⟩
  | cons r rs ih =>
    cases read : ls.lookup r with
    | none => simp [detachRoots,read] at outcome
    | some old =>
      have filtered : CopySlots (Risp.Machine.withoutRoot r ls) :=
        fun row mem => copies row (List.mem_filter.mp mem).1
      cases moved : detachRoots (Risp.Machine.withoutRoot r ls) rs with
      | none => simp [detachRoots,read,moved] at outcome
      | some answer =>
        obtain ⟨next,qs⟩ := answer
        simp [detachRoots,read,moved] at outcome
        obtain ⟨rfl,rfl⟩ := outcome
        obtain ⟨nextCopy,actions⟩ := ih filtered moved
        refine ⟨nextCopy,?_⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact copies _ (lookup_row ls read)
        · exact actions _ later

private theorem clean (m : Module) (s : State) (q : List Risp.Cleanup.Tree)
    (copied : ∀ t ∈ q, t = .copy) (tail : List Task) (values : List Operand) :
    Path m (frame s (.clean q :: tail) values) (frame s tail values) := by
  induction q with
  | nil => exact .next rfl .refl
  | cons t ts ih =>
    have eq := copied t List.mem_cons_self
    subst t
    exact .next rfl (ih (fun a mem => copied a (List.mem_cons_of_mem _ mem)))

private theorem leave (m : Module) (s : State) (rs : List Nat) (tail : List Task) (vs : List Operand)
    (unique : (s.store.map Prod.fst).Nodup) (distinct : rs.Nodup)
    (copies : CopySlots s.store) (has : ∀ r ∈ rs, ∃ c, s.store.lookup r = some c) :
    ∃ live, Path m (frame s (.leave rs::tail) vs) (frame {s with store := live} tail vs) ∧
      (live.map Prod.fst).Nodup ∧ CopySlots live ∧
      ∀ r, live.lookup r = if r ∈ rs then none else s.store.lookup r := by
  obtain ⟨live,q,moved,nodup,lookup,_⟩ := Risp.Machine.detach_preserves s.store unique rs distinct has
  obtain ⟨copied,work⟩ := detach_copies copies moved
  have first : transition m (frame s (.leave rs::tail) vs) =
      .ok (frame {s with store := live} (.clean q :: tail) vs) := by
    simp [frame,transition,Risp.Machine.perform,moved,get,getThe,set,MonadStateOf.get,MonadStateOf.set,
      StateT.get,StateT.set,StateT.run,StateT.bind,bind,pure,Except.bind,Except.pure]
  exact ⟨live,.next first (clean m _ _ work _ _),nodup,copied,lookup⟩

private theorem clean_return (m : Module) (xs : List Arg) (clock : Nat) (v : Value) :
    ∃ stop, Path m (frame {stateFor xs with nextToken := clock} [.leave (calleeKeys xs),.leave (callerKeys xs)] [.value v]) stop ∧
      Risp.Machine.returned stop = some v ∧ stop.store = [] ∧ stop.nextToken = clock ∧ stop.retired = [] := by
  let s := {stateFor xs with nextToken := clock}
  let localScope := calleeKeys xs
  let hostScope := callerKeys xs
  have newer : localScope = (List.range' xs.length xs.length).reverse := by simp [localScope,calleeKeys,List.map_reverse,(mapped_rows xs xs.length).2.2.2.2.1]
  have older : hostScope = (List.range' 0 xs.length).reverse := by simp [hostScope,callerKeys,(mapped_rows xs 0).2.2.2.2.1]
  have both : s.store.map Prod.fst = localScope ++ hostScope.reverse := by simp [s,stateFor,localScope,calleeKeys,hostScope,callerKeys]
  have unique := keys xs
  have available (r : Nat) (present : r ∈ s.store.map Prod.fst) : ∃ c, s.store.lookup r = some c := by
    obtain ⟨⟨i,c⟩,mem,rfl⟩ := List.mem_map.mp present
    exact ⟨c,lookup_mem_nodup unique mem⟩
  have disjoint (r : Nat) (inHost : r ∈ hostScope) : r ∉ localScope := by
    rw [older,List.mem_reverse,List.mem_range'_1] at inHost
    rw [newer,List.mem_reverse,List.mem_range'_1]
    omega
  obtain ⟨mid,first,uniq,copy,read⟩ := leave m s localScope [.leave hostScope] [.value v] unique
    (by rw [newer]; exact (List.reverse_perm _).symm.nodup (List.nodup_range' 1)) (already_copied xs)
    (by intro r mem; exact available _ (both ▸ List.mem_append_left _ mem))
  obtain ⟨last,second,lastUnique,_,done⟩ := leave m {s with store := mid} hostScope [] [.value v] uniq
    (by rw [older]; exact (List.reverse_perm _).symm.nodup (List.nodup_range' 1)) copy (by
      intro r mem
      obtain ⟨c,h⟩ := available r (both ▸ List.mem_append_right _ (List.mem_reverse.mpr mem))
      exact ⟨c,by simpa [read,disjoint r mem] using h⟩)
  have empty : last = [] := by
    cases eql : last with
    | nil => rfl
    | cons p rest =>
      obtain ⟨r,c⟩ := p
      have present := lookup_mem_nodup lastUnique (x:=r) (v:=c) (by simp [eql])
      rw [done] at present
      by_cases host : r ∈ hostScope
      · simp [host] at present
      · simp only [host,if_false] at present
        rw [read] at present
        by_cases localKey : r ∈ localScope
        · simp [localKey] at present
        · simp only [localKey,if_false] at present
          have mem : r ∈ s.store.map Prod.fst := List.mem_map_of_mem (lookup_row _ present)
          rw [both,List.mem_append,List.mem_reverse] at mem
          exact (mem.elim localKey host).elim
  exact ⟨_,join first second,rfl,empty,rfl,rfl⟩


theorem more_steps (m : Module) (n : Nat) {s : State} (done : Risp.Machine.run m n s = .ok v) :
    Risp.Machine.run m (n+1) s = .ok v := by
  induction n generalizing s with
  | zero =>
    cases h : Risp.Machine.returned s with
    | none => simp [Risp.Machine.run,h] at done
    | some w => simpa [Risp.Machine.run,h,pure,Except.pure] using done
  | succ n ih =>
    cases h : Risp.Machine.returned s with
    | some w => simpa [Risp.Machine.run,h,pure,Except.pure] using done
    | none =>
      cases e : transition m s with
      | error err => simp [Risp.Machine.run,h,Risp.Machine.step,StateT.run,e,bind,Except.bind] at done
      | ok t =>
        have hit : Risp.Machine.run m n t = .ok v := by
          simpa [Risp.Machine.run,h,Risp.Machine.step,StateT.run,e,bind,pure,Except.pure,Except.bind] using done
        simp only [Risp.Machine.run,h,Risp.Machine.step,StateT.run,e,bind,pure,Except.pure,Except.bind]
        exact ih hit

theorem scalar_driver (b : Body d) (xs : List Arg)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (typing : d.sig = ⟨[],xs.map Arg.formal,b.kind.ty⟩) :
    let result := b.kind.value ((b.tree.rename (argNames d)).eval (valuation xs))
    ∃ start stop cost, Risp.Machine.initial m ⟨d.label,[]⟩ (xs.map Arg.actual) = .ok start ∧
      Path m start stop ∧ Risp.Machine.returned stop = some result ∧ stop.store = [] ∧
      ∀ fuel ≥ cost, Risp.Machine.run m fuel start = .ok result := by
  dsimp only
  have start := initial_state m xs b.kind.ty d (by cases b.kind <;> rfl) (by cases b.kind <;> rfl) found publicName typing
  have read := ready_at_call b xs (by rw [typing])
  have body := checked_body b m (ctxFor xs) (stateFor xs) _ read
    [.leave (calleeKeys xs),.leave (callerKeys xs)] []
  rw [← rename_eval] at body
  obtain ⟨stop,finished,ret,empty,_⟩ := clean_return m xs 0 (b.kind.value ((b.tree.rename (argNames d)).eval (valuation xs)))
  have steps := join (entered m xs d found typing) (join body finished)
  obtain ⟨cost,done⟩ := Risp.Machine.Canonical.run_of_path steps ret
  refine ⟨_,stop,cost,start,steps,ret,empty,?_⟩
  intro fuel lower
  induction lower with
  | refl => exact done
  | step _ ih => exact more_steps _ _ ih

private theorem formals_supported (printed : renderFunction index d res expr = some code) :
    d.sig.vars = [] ∧ ∀ p ∈ d.sig.params, p.mode ≠ .shared ∧ ∃ k : Scalar, p.ty = k.ty := by
  cases hv : d.sig.vars.isEmpty with
  | false => simp [renderFunction,hv,guard,failure] at printed
  | true =>
    refine ⟨List.isEmpty_iff.mp hv,?_⟩
    intro p mem
    obtain ⟨i,atParam⟩ := List.mem_iff_getElem?.mp mem
    have inside : (p,i) ∈ d.sig.params.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr atParam
    cases hr : d.sig.params.zipIdx.mapM renderFormal with
    | none => simp [renderFunction,hv,hr,guard] at printed
    | some text =>
      obtain ⟨_,_,_,ok,_⟩ := mapM_part hr inside
      have owned : p.mode ≠ .shared := by intro shared; simp [renderFormal,shared] at ok
      refine ⟨owned,?_⟩
      cases h : scalar p.ty with
      | none => cases mode : p.mode <;> simp [renderFormal,mode,h] at ok
      | some k =>
        exact ⟨k,by cases ht : p.ty <;> simp [scalar,ht] at h <;> subst k <;> rfl⟩

/-- The portable argument premises: one valid host value of each declared type
in the same order. -/
inductive Fits : List Formal → List Input → Prop
  | nil : Fits [] []
  | cons {p : Formal} {x : Input} {ps raw} :
      (x.valid = true ∧ p.ty = x.type) → Fits ps raw → Fits (p::ps) (x::raw)

private theorem to_rows (fit : Fits ps raw) (modes : ∀ p ∈ ps, p.mode ≠ .shared ∧ ∃ k : Scalar, p.ty = k.ty) :
    ∃ xs : List Arg, xs.map Arg.formal = ps ∧ xs.map Arg.actual = raw := by
  induction fit with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons p x ps raw typed _ ih =>
    obtain ⟨tail,hp,hx⟩ := ih (fun f h => modes f (List.mem_cons_of_mem _ h))
    obtain ⟨owned,k,decl⟩ := modes p List.mem_cons_self
    have tx := decl.symm.trans typed.2
    obtain ⟨v,iv⟩ : ∃ v : k.payload, input k v = x := by
      cases k <;> cases x <;> first | contradiction | exact ⟨(),rfl⟩ | exact ⟨_,rfl⟩
    have isValid : (input k v).valid = true := iv ▸ typed.1
    let a : Arg := ⟨p.id,k,p.mode == .mutOwner,v,isValid⟩
    have af : a.formal = p := by
      cases p with
      | mk id mode ty =>
        change ty = k.ty at decl
        subst ty
        cases mode <;> first | rfl | exact (owned rfl).elim
    exact ⟨a::tail,by simp [af,hp],by simp [a,Arg.actual,iv,hx]⟩

private def readValue (k : Scalar) (x : Input) : k.payload :=
  match k,x with
  | .unit,_ => () | .word,.word n => n | .bit,.boolean b => b | .symbol,.symbol s => s
  | k,_ => Scalar.defaultValue k

/-- Rust parameter slot zero is the first supplied host value. The default is
unreachable on every variable access certified by the printed signature. -/
def targetInputs (raw : List Input) (k : Scalar) (i : Nat) : k.payload :=
  (raw[i]?.map (readValue k)).getD (Scalar.defaultValue k)

private theorem valuation_inputs (xs : List Arg) : valuation xs = targetInputs (xs.map Arg.actual) := by
  funext k i
  cases h : xs[i]? with
  | none => simp [valuation,targetInputs,List.getElem?_map,h]
  | some a =>
    simp only [valuation,targetInputs,List.getElem?_map,h,Option.map_some,Option.getD_some]
    rcases a with ⟨id,t,mu,v,ok⟩; cases t <;> cases k <;> rfl

/-- A constructor call transfers its returned tree to the host. Every fresh
identity occurs exactly once inside that tree and both frames are gone. -/
def ReturnsConstructor (m : Module) (name : String) (raw : List Input) (e : RustDatum) (vars : Valuation) : Prop :=
  let tree := e.allocate vars 0
  ∃ start stop cost, Risp.Machine.initial m ⟨name,[]⟩ raw = .ok start ∧
    Path m start stop ∧ start.nextToken = 0 ∧ stop.nextToken = (e.eval vars).size ∧
    stop.store = [] ∧ stop.retired = [] ∧
    Risp.Machine.returned stop = some (.datum tree) ∧
    (∀ token, Risp.Cleanup.count token (Risp.OwnedStore.datumTree tree) = Risp.Host.interval token 0 (e.eval vars).size) ∧
    Risp.Host.encode (.datum tree) = some (.datum (e.eval vars)) ∧
    ∀ fuel ≥ cost, nativeObservation m ⟨name,[]⟩ raw fuel =
      .ok (Risp.Core.Driver.render (.datum (e.eval vars)) ++ "\n")

private theorem datum_ready (e : RustDatum) (d : Definition) (xs : List Arg)
    (params : d.sig.params = xs.map Arg.formal) (unique : (d.sig.params.map Formal.id).Nodup)
    (bound : ∀ pair ∈ e.uses, aligned d pair = true) :
    e.ready (ctxFor xs) (stateFor xs) (fun k i => valuation xs k (argNames d i)) := by
  induction e with
  | nil | quoted => trivial
  | boolean v | word v | symbol v =>
    exact ready_from_uses v fun i t mem => argument_at_call d xs params unique i t (bound (i,t) mem)
  | cons l r il ir =>
    exact ⟨il (fun p mem => bound p (List.mem_append_left _ mem)),ir (fun p mem => bound p (List.mem_append_right _ mem))⟩

theorem constructor_driver (b : OwnedBody d) (xs : List Arg)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (typing : d.sig = ⟨[],xs.map Arg.formal,.datum⟩) :
    ReturnsConstructor m d.label (xs.map Arg.actual) b.tree (fun k i => valuation xs k (argNames d i)) := by
  let vals : Valuation := fun k i => valuation xs k (argNames d i)
  let tree := b.tree.allocate vals 0
  have init := initial_state m xs .datum d rfl rfl found publicName typing
  have ready := datum_ready b.tree d xs (by rw [typing]) b.distinct (List.all_eq_true.mp b.bound)
  have body := datum_simulation m (ctxFor xs) (stateFor xs) vals b.tree ready [.leave (calleeKeys xs),.leave (callerKeys xs)] []
  rw [b.source] at body
  obtain ⟨stop,finished,ret,empty,clock,retired⟩ := clean_return m xs b.tree.nodes (.datum tree)
  have exitState : (stateFor xs).nextToken+b.tree.nodes = b.tree.nodes := Nat.zero_add _
  rw [exitState] at body
  have path := join (entered m xs d found typing) (join body finished)
  obtain ⟨cost,done⟩ := Risp.Machine.Canonical.run_of_path path ret
  have encode : Risp.Host.encode (.datum tree) = some (.datum (b.tree.eval vals)) := by
    simp [Risp.Host.encode,tree,allocation_erases]
  refine ⟨_,stop,cost,init,path,rfl,clock.trans (allocation_size b.tree vals).symm,empty,retired,ret,?_,encode,?_⟩
  · simpa only [allocation_size] using allocation_range b.tree vals 0
  intro fuel enough
  have run : Risp.Machine.run m fuel (startState d.label xs) = .ok (.datum tree) := by
    induction enough with
    | refl => exact done
    | step _ ih => exact more_steps _ _ ih
  simp [nativeObservation,init,run,encode,vals,pure,bind,Except.bind,Except.pure]

private theorem constructor_actuals (b : OwnedBody d)
    (printed : renderFunction index d res expr = some code)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (datum : d.sig.result = .datum) (fits : Fits d.sig.params raw) :
    ReturnsConstructor m d.label raw b.tree (fun k id => targetInputs raw k (argNames d id)) := by
  obtain ⟨plain,supported⟩ := formals_supported printed
  obtain ⟨xs,params,actuals⟩ := to_rows fits supported
  have sig : d.sig = ⟨[],xs.map Arg.formal,.datum⟩ := by rw [params,←datum,←plain]
  have call := constructor_driver b xs found publicName sig
  rwa [valuation_inputs,actuals] at call

/-- Exact emitted code, host argument validation, allocation, ownership
transfer, frame cleanup and output encoding for every accepted constructor
definition and every valid host call. -/
theorem checked_constructor_call (pass : constructorModule m = some bytes)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (datum : d.sig.result = .datum) :
    ∃ (b : OwnedBody d) (i : Nat) (code before after : String),
      renderFunction i d "Dat" (b.tree.render (argNames d)) = some code ∧ bytes = before ++ code ++ after ∧
      ∀ raw, Fits d.sig.params raw →
        ReturnsConstructor m d.label raw b.tree (fun k id => targetInputs raw k (argNames d id)) := by
  obtain ⟨b,i,f,pre,post,printed,image,_⟩ := checked_constructors pass (List.mem_of_find?_eq_some found) datum
  exact ⟨b,i,f,pre,post,printed,image,fun _ fits => constructor_actuals b printed found publicName datum fits⟩

private theorem scalar_actuals (b : Body d) (printed : renderFunction index d res expr = some code)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (fits : Fits d.sig.params raw) :
    let target := (b.tree.rename (argNames d)).eval (targetInputs raw)
    ∃ start stop cost, Risp.Machine.initial m ⟨d.label,[]⟩ raw = .ok start ∧
      Path m start stop ∧ stop.store = [] ∧ Risp.Machine.returned stop = some (b.kind.value target) ∧
      ∀ fuel ≥ cost, nativeObservation m ⟨d.label,[]⟩ raw fuel =
        .ok (Risp.Core.Driver.render (input b.kind target) ++ "\n") := by
  obtain ⟨plain,supported⟩ := formals_supported printed
  dsimp only
  obtain ⟨xs,params,actuals⟩ := to_rows fits supported
  have sig : d.sig = ⟨[],xs.map Arg.formal,b.kind.ty⟩ := by rw [params,b.result,← plain]
  obtain ⟨start,stop,cost,init,path,ret,empty,ran⟩ := scalar_driver b xs found publicName sig
  rw [valuation_inputs,actuals] at ret ran
  rw [actuals] at init
  refine ⟨start,stop,cost,init,path,empty,ret,?_⟩
  intro fuel enough
  have encode (k : Scalar) (v : k.payload) : Risp.Host.encode (k.value v) = some (input k v) := by cases k <;> rfl
  simp [nativeObservation,init,ran fuel enough,encode,bind,Except.bind,pure,Except.pure]

/-- Every public scalar function in an accepted emitted module returns its
target expression's value for *every* valid portable argument vector, with a
finite sufficient step bound and both frames removed from the source store. -/
theorem checked_public_call {m : Module} (pass : constructorModule m = some bytes)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (scalarResult : d.sig.result ≠ .datum) :
    ∃ (b : Body d) (i : Nat) (code before after : String),
      functionText i d b = some code ∧ bytes = before ++ code ++ after ∧
      ∀ raw, Fits d.sig.params raw →
        let target := (b.tree.rename (argNames d)).eval (targetInputs raw)
        ∃ start stop cost, Risp.Machine.initial m ⟨d.label,[]⟩ raw = .ok start ∧
          Path m start stop ∧ stop.store = [] ∧ Risp.Machine.returned stop = some (b.kind.value target) ∧
          ∀ fuel ≥ cost, nativeObservation m ⟨d.label,[]⟩ raw fuel =
            .ok (Risp.Core.Driver.render (input b.kind target) ++ "\n") := by
  obtain ⟨b,i,fn,left,right,printed,text,_⟩ := checked_mixed_scalar pass (List.mem_of_find?_eq_some found) scalarResult
  exact ⟨b,i,fn,left,right,printed,text,fun _ fits => scalar_actuals b printed found publicName fits⟩

private theorem decode_fits (ok : Risp.Host.decodeArgs root token ps raw = some members) : Fits ps raw := by
  induction ps generalizing raw root token members with
  | nil => cases raw with | nil => exact .nil | cons a xs => contradiction
  | cons p ps ih =>
    cases raw with
    | nil => contradiction
    | cons x xs =>
      by_cases valid : x.valid = true ∧ p.ty = x.type
      · cases h : Risp.Host.decodeArgs (root+1) (token+x.size) ps xs with
        | none => simp [Risp.Host.decodeArgs,valid,guard,h] at ok
        | some rest => exact .cons valid (ih h)
      · simp [Risp.Host.decodeArgs,valid,guard,failure] at ok

mutual
private theorem subst_empty : ∀ t : Ty, t.subst [] = t
  | .pair a b => by simp [Ty.subst,subst_empty a,subst_empty b]
  | .function a b => by simp [Ty.subst,subst_list a,subst_empty b]
  | .var _ => rfl | .word => rfl | .unit => rfl | .datum => rfl | .symbol => rfl | .bool => rfl
private theorem subst_list : ∀ xs : Risp.Core.TyList, xs.subst [] = xs
  | .nil => rfl
  | .cons a b => by simp [Risp.Core.TyList.subst,subst_empty a,subst_list b]
end

private theorem validated_fits (ok : Risp.Machine.initial m ⟨d.label,[]⟩ raw = .ok start)
    (found : m.defs.find? (·.label == d.label) = some d) (plain : d.sig.vars = []) : Fits d.sig.params raw := by
  have actualSig : (Label.mk d.label []).signature m.program.globals = some d.sig := by
    simp [Label.signature,Risp.Core.Module.program,found,Risp.Core.Sig.instantiate,plain,guard,subst_empty,List.map_id_fun']
    rw [←plain]
  unfold Risp.Machine.initial at ok
  dsimp only at ok
  split at ok
  · rename_i instantiated actuals accepted
    obtain ⟨decl,_,inputs⟩ := Risp.Host.request_parts accepted
    have hs : instantiated = d.sig := Option.some.inj (decl.symm.trans actualSig)
    exact hs ▸ decode_fits inputs
  · contradiction

/-- The argument predicate used by the all-input theorem is equivalent to the
actual §19 driver's validation for this public compiled function. -/
theorem fits_iff_initial (pass : constructorModule m = some bytes)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    : Fits d.sig.params raw ↔ ∃ start, Risp.Machine.initial m ⟨d.label,[]⟩ raw = .ok start := by
  by_cases result : d.sig.result = .datum
  · obtain ⟨_,_,_,_,_,printed,_,calls⟩ := checked_constructor_call pass found publicName result
    constructor
    · intro fits
      obtain ⟨s,_,_,init,_⟩ := calls raw fits
      exact ⟨s,init⟩
    · rintro ⟨_,init⟩
      exact validated_fits init found (formals_supported printed).1
  · obtain ⟨_,_,_,_,_,printed,_,calls⟩ := checked_public_call pass found publicName result
    constructor
    · intro fits
      obtain ⟨s,_,_,init,_⟩ := calls raw fits
      exact ⟨s,init⟩
    · rintro ⟨_,init⟩
      exact validated_fits init found (formals_supported printed).1

private def targetOutput (d : Definition) (raw : List Input) : Option String :=
  if d.sig.result = .datum then
    (constructorBody d).map fun b => Risp.Core.Driver.render (.datum (b.tree.eval fun k i => targetInputs raw k (argNames d i))) ++ "\n"
  else
    (body? d).map fun b => Risp.Core.Driver.render (input b.kind ((b.tree.rename (argNames d)).eval (targetInputs raw))) ++ "\n"

private theorem target_output_sound (pass : constructorModule m = some bytes)
    (found : m.defs.find? (·.label == d.label) = some d) (publicName : Risp.LastUse.Front.identifier d.label = true)
    (fit : Fits d.sig.params raw) (prediction : targetOutput d raw = some result) :
    ∃ cost, ∀ fuel ≥ cost, nativeObservation m ⟨d.label,[]⟩ raw fuel = .ok result := by
  by_cases datum : d.sig.result = .datum
  · obtain ⟨_,_,_,_,_,printed,_,_⟩ := checked_constructors pass (List.mem_of_find?_eq_some found) datum
    cases bOk : constructorBody d with
    | none => simp [targetOutput,datum,bOk] at prediction
    | some b =>
      obtain ⟨_,_,cost,_,_,_,_,_,_,_,_,_,runs⟩ := constructor_actuals b printed found publicName datum fit
      simp [targetOutput,datum,bOk] at prediction
      exact ⟨cost,prediction ▸ runs⟩
  · obtain ⟨_,_,_,_,_,printed,_,_⟩ := checked_mixed_scalar pass (List.mem_of_find?_eq_some found) datum
    cases bOk : body? d with
    | none => simp [targetOutput,datum,bOk] at prediction
    | some b =>
      obtain ⟨_,_,cost,_,_,_,_,runs⟩ := scalar_actuals b printed found publicName fit
      simp [targetOutput,datum,bOk] at prediction
      exact ⟨cost,prediction ▸ runs⟩

/-- Predict the output of a call using the verified Rust AST and actual host
parameter slots. This entry point checks a whole translation unit and the
public request before evaluating the target expression. -/
def predict (m : Module) (bytes name : String) (raw : List Input) : Except String String := do
  unless constructorModule m == some bytes do throw "emitted Rust module differs from the verified translation"
  let some d := m.defs.find? (·.label == name) | throw "InterfaceError: unknown function"
  unless d.label == name && Risp.LastUse.Front.identifier d.label do throw "InterfaceError: private name"
  let _ ← Risp.Machine.initial m ⟨name,[]⟩ raw
  let some result := targetOutput d raw | throw "function is outside the verified result grammar"
  return result

theorem predict_sound (accepted : predict m bytes name raw = .ok result) :
    ∃ cost, ∀ fuel ≥ cost, nativeObservation m ⟨name,[]⟩ raw fuel = .ok result := by
  unfold predict at accepted
  by_cases output : constructorModule m = some bytes
  · cases found : m.defs.find? (·.label == name) with
    | none => simp [output,found,throw] at accepted
    | some d =>
      by_cases visible : d.label = name ∧ Risp.LastUse.Front.identifier d.label = true
      · obtain ⟨rfl,idOK⟩ := visible
        cases init : Risp.Machine.initial m ⟨d.label,[]⟩ raw with
        | error err => simp [output,found,idOK,init,bind,Except.bind] at accepted
        | ok start =>
          cases predicts : targetOutput d raw with
          | none => simp [output,found,idOK,init,predicts,throw,bind,Except.bind] at accepted
          | some text =>
            simp [output,found,idOK,init,predicts,pure,bind,Except.bind,Except.pure] at accepted
            subst result
            exact target_output_sound output found idOK ((fits_iff_initial output found idOK).mpr ⟨_,init⟩) predicts
      · simp [output,found,visible,pure,bind,Except.bind,Except.pure,throw] at accepted
  · simp [output,pure,bind,Except.bind,Except.pure,throw] at accepted

#print axioms constructor_driver
#print axioms checked_constructor_call
#print axioms scalar_driver
#print axioms checked_public_call
#print axioms fits_iff_initial
#print axioms predict_sound

end Risp.Compiler.Invocation
