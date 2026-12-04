import StdlibMachine
namespace Risp.Core.Library
open Risp.Machine (State Task Operand Context Address transition descend)
open Risp.Stdlib (Datum spineLength)

/-- A borrowed argument stays in host root zero while library code runs. -/
private def backing (whole : Datum) (args : List Operand) (work : List Task) (n a k : Nat) : State :=
  {store := [(0,.value (.datum whole))], nextRoot := n, nextActivation := a, nextToken := k,
   operands := args, work := work}
private def atSpine (whole : Datum) (p : List Bool) (args : List Operand) (work : List Task) (a k : Nat) : State :=
  let ctx : Context := ⟨[(154,.handle ⟨0,[],p⟩ false)],[],a⟩
  backing whole args (.eval ctx spineBody :: work) 1 (a+1) k
private def advance (n : Nat) (s : State) : Except String State :=
  match n with
  | 0 => .ok s
  | n+1 => do advance n (← transition image s)
private theorem path_of_advance (h : advance n s = .ok t) : Risp.Machine.Canonical.Path image s t := by
  induction n generalizing s with
  | zero => cases h; exact .refl
  | succ n ih =>
    cases e : transition image s with
    | error err => simp [advance,e,bind,Except.bind] at h
    | ok next => exact .next e (ih (by simpa [advance,e,bind,Except.bind] using h))
private theorem join (p : Risp.Machine.Canonical.Path image s t) (q : Risp.Machine.Canonical.Path image t u) :
    Risp.Machine.Canonical.Path image s u := by
  induction p with
  | refl => exact q
  | next step _ ih => exact .next step (ih q)
private theorem tail_at {id : Nat} (whole : Datum) (p : List Bool) (h t : Datum) (found : descend whole p = some (.cons id h t)) :
    descend whole (p ++ [true]) = some t := by
  induction p generalizing whole with
  | nil => cases found; rfl
  | cons side path ih => cases whole <;> simp [descend] at found ⊢; exact ih _ found

/-- The callee scope closes, the caller adds one, and the cons arm closes. -/
private def resumeAdd := [Task.leave [], .primitive .add, .leave []]

private theorem enter_tail (whole h t : Datum) (id : Nat) (p : List Bool) (args : List Operand) (work : List Task) (a k : Nat)
    (found : descend whole p = some (.cons id h t)) :
    advance 12 (atSpine whole p args work a k) =
      .ok (atSpine whole (p ++ [true]) (.value (.word 1)::args) (resumeAdd ++ work) (a+1) k) := by
  have child := tail_at whole p h t found
  cases p with
  | nil => cases found; rfl
  | cons side p =>
    conv => lhs; cbv
    simp only [descend] at found
    rw [found]
    conv => lhs; cbv
    conv at child => lhs; cbv
    rw [child]
    conv => lhs; cbv
    conv => rhs; cbv

/-- Follow shared tail descriptors through recursive calls on the very same backing tree. -/
private theorem eval_spine (whole d : Datum) (p : List Bool) (found : descend whole p = some d)
    (args : List Operand) (work : List Task) (a k : Nat) :
    ∃ n b, Risp.Machine.Canonical.Path image (atSpine whole p args work a k)
      (backing whole (.value (.word (UInt32.ofNat (spineLength d))) :: args) work n b k) := by
  induction d generalizing p args work a with
  | cons id h t _ ih =>
    obtain ⟨n,b,child⟩ := ih (p ++ [true]) (tail_at whole p h t found) (.value (.word 1)::args) (resumeAdd ++ work) (a+1)
    refine ⟨n,b,join (path_of_advance (enter_tail whole h t id p args work a k found)) (join child ?_)⟩
    have word : 1 + UInt32.ofNat (spineLength t) = UInt32.ofNat (spineLength (.cons id h t)) := by simp [spineLength]
    rw [← word]
    exact path_of_advance (n := 5) rfl
  | _ =>
    cases p with
    | nil => cases found; first | exact ⟨_,_,path_of_advance (n := 6) rfl⟩ | exact ⟨_,_,path_of_advance (n := 7) rfl⟩
    | cons side p =>
      simp only [descend] at found
      first
      | refine ⟨1,a+1,path_of_advance (n := 6) ?_⟩
        conv => lhs; cbv
        rw [found]; rfl
      | refine ⟨2,a+1,path_of_advance (n := 7) ?_⟩
        conv => lhs; cbv
        rw [found]; rfl


/-- Evaluation of the checked recursive body returns the tail length modulo 2³².
    The suspended caller retains its operands, continuation, backing tree and token counter. -/
theorem spine_exec (d : Datum) (args : List Operand) (work : List Task) (activation fresh : Nat) :
    ∃ nextRoot nextActivation, Risp.Machine.Canonical.Path image
      (atSpine d [] args work activation fresh)
      (backing d (.value (.word (UInt32.ofNat (spineLength d))) :: args) work nextRoot nextActivation fresh) :=
  eval_spine d d [] rfl args work activation fresh


private def hostStart (f : String) (d : Risp.Host.HostDatum) : State :=
  backing (Risp.Host.decorate 0 d) [.shared ⟨0,[],[]⟩]
    [.charge .hostActual, .dispatch (some ⟨f,[]⟩) 1, .leave [0]] 1 1 d.size

private theorem spine_init (d : Risp.Host.HostDatum) (valid : d.valid = true) :
    Risp.Machine.initial image ⟨"spine",[]⟩ [.datum d] = .ok (hostStart "spine" d) := by
  have rows : Risp.Host.decodeArgs 0 0 [⟨154,.shared,.datum⟩] [.datum d] =
      some [Risp.Host.pass 0 0 .shared (.datum d)] := by
    simp [Risp.Host.decodeArgs,Risp.Host.Input.valid,Risp.Host.Input.type,valid,guard]
  let sig : Sig := ⟨[],[⟨154,.shared,.datum⟩],.word⟩
  have request : Risp.Host.decodeRequest image.program.globals
      ((image.defs.map Definition.label).filter Risp.LastUse.Front.identifier) ⟨"spine",[]⟩ [.datum d] =
      some (sig,[Risp.Host.pass 0 0 .shared (.datum d)]) := by
    change ((Risp.Host.decodeArgs 0 0 [⟨154,.shared,.datum⟩] [.datum d]).bind (fun as => some (sig,as))) = _
    rw [rows]; rfl
  unfold Risp.Machine.initial
  dsimp only
  rw [request]; rfl

private theorem tag_init (d : Risp.Host.HostDatum) (valid : d.valid = true) :
    Risp.Machine.initial image ⟨"is-cons",[]⟩ [.datum d] = .ok (hostStart "is-cons" d) := by
  have rows : Risp.Host.decodeArgs 0 0 [⟨25,.shared,.datum⟩] [.datum d] =
      some [Risp.Host.pass 0 0 .shared (.datum d)] := by
    simp [Risp.Host.decodeArgs,Risp.Host.Input.valid,Risp.Host.Input.type,valid,guard]
  let sig : Sig := ⟨[],[⟨25,.shared,.datum⟩],.bool⟩
  have request : Risp.Host.decodeRequest image.program.globals
      ((image.defs.map Definition.label).filter Risp.LastUse.Front.identifier) ⟨"is-cons",[]⟩ [.datum d] =
      some (sig,[Risp.Host.pass 0 0 .shared (.datum d)]) := by
    change ((Risp.Host.decodeArgs 0 0 [⟨25,.shared,.datum⟩] [.datum d]).bind (fun as => some (sig,as))) = _
    rw [rows]; rfl
  unfold Risp.Machine.initial
  dsimp only
  rw [request]; rfl

private def onCleanup (c : Risp.Cleanup.State) (v : Risp.CallMachine.Value) (n a k : Nat) : State :=
  {nextRoot := n,nextActivation := a,nextToken := k,retired := c.retired,operands := [.value v],work := [.clean c.work]}

private theorem cleanup_edge (c u : Risp.Cleanup.State) (slot : c.slot = .hole) (held : c.held = [])
    (edge : Risp.Cleanup.clean c = some u) (v : Risp.CallMachine.Value) (n a k : Nat) :
    transition image (onCleanup c v n a k) = .ok (onCleanup u v n a k) := by
  cases c with
  | mk slot' held' work retired =>
    dsimp only at slot held
    subst slot'; subst held'
    cases work with
    | nil => contradiction
    | cons head tail =>
      simp [onCleanup,transition,Risp.Machine.perform,StateT.run,get,getThe,set,MonadStateOf.get,
        MonadStateOf.set,StateT.get,StateT.set,StateT.bind,bind,pure,Except.bind,Except.pure,edge]

private theorem cleanup_path (c u : Risp.Cleanup.State) (slot : c.slot = .hole) (held : c.held = [])
    (prefix_ : Risp.Cleanup.Prefix c u) (v : Risp.CallMachine.Value) (n a k : Nat) :
    Risp.Machine.Canonical.Path image (onCleanup c v n a k) (onCleanup u v n a k) ∧
      u.slot = .hole ∧ u.held = [] := by
  induction prefix_ with
  | entry => exact ⟨.refl,slot,held⟩
  | step pre edge ih =>
    obtain ⟨path,sl,he⟩ := ih
    have stable := Risp.Cleanup.cleanup_step edge
    exact ⟨join path (.next (cleanup_edge _ _ sl he edge _ _ _ _) .refl),stable.1.trans sl,stable.2.1.trans he⟩

private theorem driver_returns (d : Risp.Host.HostDatum) (n a : Nat) (v : Risp.CallMachine.Value) :
    ∃ out, Risp.Machine.Canonical.Path image
      (backing (Risp.Host.decorate 0 d) [.value v] [.leave [],.leave [0]] n a d.size) out ∧
      Risp.Machine.returned out = some v := by
  let c : Risp.Cleanup.State := ⟨.hole,[],[Risp.OwnedStore.datumTree (Risp.Host.decorate 0 d)],[]⟩
  have accounted : Risp.Cleanup.Partition d.size c := by
    intro token
    simp [c,Risp.Cleanup.total,Risp.Cleanup.count,Risp.Cleanup.forest,Risp.Cleanup.retiredCount,
      Risp.Host.decorate_range,Risp.Host.interval]
  obtain ⟨u,path,done⟩ := Risp.Cleanup.cleanup_finishes c accounted
  have entry : advance 3 (backing (Risp.Host.decorate 0 d) [.value v] [.leave [],.leave [0]] n a d.size) =
      .ok (onCleanup c v n a d.size) := rfl
  let final := {(onCleanup u v n a d.size) with work := []}
  have last : transition image (onCleanup u v n a d.size) = .ok final := by
    cases u with | mk _ _ q _ => dsimp only at done; subst q; rfl
  exact ⟨final,join (path_of_advance entry) (join (cleanup_path c u rfl rfl path v n a d.size).1 (.next last .refl)),rfl⟩

private theorem run_of_steps (path : Risp.Machine.Canonical.Path image start stop)
    (ret : Risp.Machine.returned stop = some v) : ∃ n, Risp.Machine.run image n start = .ok v := by
  induction path with
  | refl => exact ⟨0,by simp [Risp.Machine.run,ret]⟩
  | @next s t _ edge rest ih =>
    obtain ⟨n,h⟩ := ih ret
    cases work : s.work with
    | nil => simp [transition,work] at edge
    | cons task more => exact ⟨n+1,by simp [Risp.Machine.run,Risp.Machine.returned,work,Risp.Machine.step,
        StateT.run,edge,bind,Except.bind,pure,Except.pure,h]⟩

/-- The observable result of a complete portable call, including host-frame cleanup. -/
def Returns (m : Module) (f : String) (args : List Risp.Host.Input) (v : Risp.CallMachine.Value) :=
  ∃ initial ticks, Risp.Machine.initial m ⟨f,[]⟩ args = .ok initial ∧
    Risp.Machine.run m ticks initial = .ok v

/-- Mathematical tail-chain count on undecorated portable data. -/
def tailCount : Risp.Host.HostDatum → Nat
  | .cons _ t => 1 + tailCount t
  | _ => 0

private theorem decorated_count (d : Risp.Host.HostDatum) (first : Nat) :
    spineLength (Risp.Host.decorate first d) = tailCount d := by
  induction d generalizing first <;> simp_all [spineLength,Risp.Host.decorate,tailCount]

theorem spine_host (d : Risp.Host.HostDatum) (valid : d.valid = true) :
    Returns image "spine" [.datum d] (.word (UInt32.ofNat (tailCount d))) := by
  obtain ⟨n,a,body⟩ := spine_exec (Risp.Host.decorate 0 d) [] [.leave [],.leave [0]] 1 d.size
  obtain ⟨out,clean,done⟩ := driver_returns d n a (.word (UInt32.ofNat (spineLength (Risp.Host.decorate 0 d))))
  have entry : advance 4 (hostStart "spine" d) = .ok (atSpine (Risp.Host.decorate 0 d) [] [] [.leave [],.leave [0]] 1 d.size) := rfl
  obtain ⟨ticks,ran⟩ := run_of_steps (join (path_of_advance entry) (join body clean)) done
  exact ⟨_,ticks,spine_init d valid, by simpa [decorated_count] using ran⟩

private def tagEntry (d : Datum) (work : List Task) (k : Nat) : State :=
  let ctx : Context := ⟨[(25,.handle ⟨0,[],[]⟩ false)],[],1⟩
  backing d [] (.eval ctx tagBody :: work) 1 2 k

def outerCons : Risp.Host.HostDatum → Bool
  | .cons .. => true
  | _ => false

theorem tag_host (d : Risp.Host.HostDatum) (valid : d.valid = true) :
    Returns image "is-cons" [.datum d] (.boolean (outerCons d)) := by
  let rest : List Task := [.leave [],.leave [0]]
  have entry : advance 4 (hostStart "is-cons" d) = .ok (tagEntry (Risp.Host.decorate 0 d) rest d.size) := rfl
  have branch (tree : Datum) : ∃ n, Risp.Machine.Canonical.Path image (tagEntry tree rest d.size)
      (backing tree [.value (.boolean (Risp.Stdlib.consTag tree))] rest n 2 d.size) := by
    cases tree <;> first | exact ⟨_,path_of_advance (n := 6) rfl⟩ | exact ⟨_,path_of_advance (n := 7) rfl⟩
  obtain ⟨n,body⟩ := branch (Risp.Host.decorate 0 d)
  obtain ⟨out,clean,done⟩ := driver_returns d n 2 (.boolean (Risp.Stdlib.consTag (Risp.Host.decorate 0 d)))
  obtain ⟨ticks,ran⟩ := run_of_steps (join (path_of_advance entry) (join body clean)) done
  exact ⟨_,ticks,tag_init d valid,by cases d <;> exact ran⟩


/-- A valid host symbol constructs a fresh proper singleton with the supplied spelling. -/
theorem singleton_host (s : String) (valid : Risp.CallMachine.validSymbol s = true) :
    Returns image "singleton-symbol" [.symbol s] (.datum (.cons 2 (.sym 0 s) (.nil 1))) := by
  let sig : Sig := ⟨[],[⟨308,.owned,.symbol⟩],.datum⟩
  have rows : Risp.Host.decodeArgs 0 0 [⟨308,.owned,.symbol⟩] [.symbol s] =
      some [Risp.Host.pass 0 0 .owned (.symbol s)] := by
    simp [Risp.Host.decodeArgs,Risp.Host.Input.valid,Risp.Host.Input.type,valid,guard]
  have request : Risp.Host.decodeRequest image.program.globals
      ((image.defs.map Definition.label).filter Risp.LastUse.Front.identifier) ⟨"singleton-symbol",[]⟩ [.symbol s] =
      some (sig,[Risp.Host.pass 0 0 .owned (.symbol s)]) := by
    change ((Risp.Host.decodeArgs 0 0 [⟨308,.owned,.symbol⟩] [.symbol s]).bind (fun xs => some (sig,xs))) = _
    rw [rows]; rfl
  refine ⟨_,64,?_,singleton_exec s⟩
  unfold Risp.Machine.initial
  dsimp only
  rw [request]; rfl

/-- All three portable contracts hold for the machine image obtained by preparing
    the bytes of the shipped library. The source, resolver and function labels are fixed. -/
theorem shipped_library : ∃ c, Source.prepare source.toUTF8 = .ok c ∧
    (∀ d : Risp.Host.HostDatum, d.valid = true →
      Returns c.image "spine" [.datum d] (.word (UInt32.ofNat (tailCount d)))) ∧
    (∀ d : Risp.Host.HostDatum, d.valid = true → Returns c.image "is-cons" [.datum d]
      (.boolean (outerCons d))) ∧
    (∀ s : String, Risp.CallMachine.validSymbol s = true → Returns c.image "singleton-symbol" [.symbol s]
      (.datum (.cons 2 (.sym 0 s) (.nil 1)))) := by
  have prepared := source_image
  cases result : Source.prepare source.toUTF8 with
  | error e =>
    rw [result] at prepared
    change (Except.error e : Except String Module) = .ok image at prepared
    cases prepared
  | ok c =>
    rw [result] at prepared
    have same : c.image = image := Except.ok.inj prepared
    refine ⟨c,rfl,?_⟩
    rw [same]
    exact ⟨spine_host,tag_host,singleton_host⟩

#print axioms shipped_library
#print axioms spine_exec
#print axioms spine_host
#print axioms tag_host
#print axioms singleton_host

end Risp.Core.Library
