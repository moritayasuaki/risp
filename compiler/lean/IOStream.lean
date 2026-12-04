import IOFactorySound
import IOCEK

/-! Demand-driven iteration with a private, abstract cursor. Each finite prefix
includes the reports of the open, polls and higher-order callbacks. An input
error and a failed callback travel on different channels. -/
namespace Risp.IOStream
open IOEffects IOCompiler IOCompiler.Observation IORows IOFactoryRows

abbrev Pull (cursor : Type) := cursor → Tree (Except String (Option (Val × cursor)))

def finish (recover : Bool) (result : Except String Unit) : Tree Val :=
  match recover, result with
  | false, .ok () => .done .unit
  | false, .error e => .failed e
  | true, .ok () => .done (.pair (.boolean true) (.pair .unit (.str "")))
  | true, .error e => .done (.pair (.boolean false) (.pair .unit (.str e)))

def proceed (v : Val) (next : Unit → Tree Val) (recover : Bool) : Tree Val :=
  match v with
  | .unit | .boolean true => next ()
  | .boolean false => finish recover (.ok ())
  | _ => .failed "invalid record callback result"

/-- Fuel counts demands for the purpose of finite observations; it places no
size limit on the cursor or the host file. The tail is evaluated on demand. -/
def loop (pull : Pull κ) (call : Val → Tree Val) (recover : Bool) : Nat → κ → Tree Val
  | 0, _ => .cutoff
  | fuel+1, pos => (pull pos).bind fun
    | .error e => finish recover (.error e)
    | .ok none => finish recover (.ok ())
    | .ok (some (v,tail)) => (call v).bind fun result =>
      proceed result (fun _ => loop pull call recover fuel tail) recover

private theorem finish_bound (recover : Bool) (r : Except String Unit) :
    Within row (finish recover r) := by
  cases recover <;> cases r <;> trivial

theorem loop_bound (pull : Pull κ) (call : Val → Tree Val) (recover : Bool)
    (readable : ∀ pos, Bounds row (fun r => ∀ v tail, r = .ok (some (v,tail)) → Within row (call v)) (pull pos)) :
    ∀ fuel pos, Within row (loop pull call recover fuel pos) := by
  intro fuel
  induction fuel with
  | zero => intro pos; trivial
  | succ n ih =>
    intro pos
    apply bounds_bind (readable pos)
    intro r ok
    cases r with
    | error e => exact finish_bound _ _
    | ok val =>
      cases val with
      | none => exact finish_bound _ _
      | some pair =>
        obtain ⟨v,tail⟩ := pair
        apply bounds_bind (ok v tail rfl)
        intro res _
        cases res with
        | unit => exact ih tail
        | boolean b =>
          cases b with
          | false => exact finish_bound _ _
          | true => exact ih tail
        | _ => trivial

def scan (d : Dispatch) (operands : Tree (String × Val))
    (start : String → Tree (Except String κ)) (pull : Pull κ) (fuel : Nat) (recover : Bool) : Tree Val :=
  operands.bind fun (path,callback) => (start path).bind fun
    | .error e => finish recover (.error e)
    | .ok pos => loop pull (fun v => applyFn d callback [v]) recover fuel pos

/-- The native helper returns reader errors as a value and propagates callback
errors through its outer result. The emitter applies recovery after the loop. -/
def visit (pull : Pull κ) (call : Val → Tree Val) : Nat → κ → Tree (Except String Unit)
  | 0, _ => .cutoff
  | n+1, pos => (pull pos).bind fun
    | .error e => .done (.error e)
    | .ok none => .done (.ok ())
    | .ok (some (v,tail)) => (call v).bind fun
      | .unit | .boolean true => visit pull call n tail
      | .boolean false => .done (.ok ())
      | _ => .failed "invalid record callback result"

theorem visit_correct (pull : Pull κ) (call : Val → Tree Val) (recover : Bool) :
    ∀ n pos, (visit pull call n pos).bind (finish recover) = loop pull call recover n pos := by
  intro n
  induction n with
  | zero => intro pos; rfl
  | succ n ih =>
    intro pos
    simp only [visit, loop, Tree.bind_assoc]
    congr 1
    funext r
    cases r with
    | error => rfl
    | ok item =>
      cases item with
      | none => rfl
      | some item =>
        obtain ⟨v,tail⟩ := item
        simp only [Tree.bind_assoc]
        congr 1
        funext r
        cases r with
        | boolean b => cases b <;> first | rfl | exact ih tail
        | unit => exact ih tail
        | _ => rfl

def compiled (d : Dispatch) (ops : Tree (String × Val))
    (start : String → Tree (Except String κ)) (pull : Pull κ) (fuel : Nat) (recover : Bool) : Tree Val :=
  ops.bind fun (path,callback) => ((start path).bind fun
    | .error e => .done (.error e)
    | .ok pos => visit pull (fun v => applyFn d callback [v]) fuel pos).bind (finish recover)

theorem compile_correct (p : Program) (depth : Nat) (ops : Tree (String × Val))
    (start : String → Tree (Except String κ)) (pull : Pull κ) (fuel : Nat) (recover : Bool) :
    compiled (native (compileProgram p) depth) ops start pull fuel recover =
      scan (IOCEK.invoke p depth) ops start pull fuel recover := by
  rw [native_eq_source, IOCEK.invoke_eq_source]
  simp only [compiled, scan, Tree.bind_assoc]
  congr 1
  funext a
  obtain ⟨path,cb⟩ := a
  congr 1
  funext opened
  cases opened with
  | error => rfl
  | ok pos => exact visit_correct _ _ _ _ _

/-- The Rust checker unions the immediate operand rows with reading the file
and the latent invocation row of the callback. -/
def scheme (path callback : Summary) : Scheme :=
  path 0 ++ callback 0 ++ [.op .readFile] ++ callback 1

/-- Instantiate the callback's latent contract using the ordinary higher-order
compiler theorem. The same handler and starting state yield the same complete
report and every reported operation belongs to the instantiated stream row.
Decoded values and the cursor's read discipline are explicit hypotheses. -/
theorem inferred_observations (ds : Decls) (depth fuel : Nat) (recover : Bool)
    (path callback : Summary) (ρ : Nat → StageRows) (ops : Tree (String × Val))
    (start : String → Tree (Except String κ)) (pull : Pull κ) (h : Handler σ) (s : σ)
    (args : Bounds (denote ρ (path 0 ++ callback 0))
      (fun a => a.2 ∈ callbacks a.2 ∧ ValOK ds (fun k => denote ρ (callback (k+1))) a.2) ops)
    (opening : ∀ p, Within [.readFile] (start p))
    (reading : ∀ pos, Bounds [.readFile] (fun r => ∀ v tail,
      r = .ok (some (v,tail)) → ValidArgs (addressTaken ds) [v]) (pull pos)) :
    let p := fun n => ds.lookup n
    let x := observe h (scan (IOCEK.invoke p depth) ops start pull fuel recover) s
    let y := observe h (compiled (native (compileProgram p) depth) ops start pull fuel recover) s
    let row := denote ρ (scheme path callback)
    y = x ∧ (∀ e ∈ x.events, e.request.effect ∈ row) ∧
            (∀ e ∈ y.events, e.request.effect ∈ row) := by
  dsimp only
  rw [compile_correct, IOCEK.invoke_eq_source, and_self]
  refine ⟨rfl, events_within _ _ _ ?_⟩
  let row := denote ρ (scheme path callback)
  have opSub : denote ρ (path 0 ++ callback 0) ⊆ row := by
    intro op mem; simp [row,scheme,denote] at mem ⊢; grind
  have readSub : [.readFile] ⊆ row := by
    intro op mem; simp_all [row,scheme,denote,List.mem_append]
  have cbSub : denote ρ (callback 1) ⊆ row := by
    intro op mem; simp_all [row,scheme,denote,List.mem_append]
  apply bounds_bind (widen opSub (fun _ h => h) _ args)
  rintro ⟨p,cb⟩ ⟨member,good⟩
  apply bounds_bind (widen readSub (fun _ h => h) _ (opening p))
  intro opened _
  cases opened with
  | error e => exact finish_bound _ _
  | ok pos =>
    apply loop_bound
    intro c
    apply widen readSub _ _ (reading c)
    intro record ok v tail hv
    exact widen cbSub (fun _ _ => True.intro) _ (good.call cb member depth [v] (ok v tail hv))

/-- Early stop leaves the host in the callback's final state and issues no
further poll, even when the unread tail is malformed. -/
theorem stop_before_tail (h : Handler σ) (pull : Pull κ) (call : Val → Tree Val)
    (recover : Bool) (n : Nat) (pos tail : κ) (v : Val) (s polled after : σ)
    (record : run h (pull pos) s = (.ok (.ok (some (v,tail))), polled))
    (stop : run h (call v) polled = (.ok (.boolean false), after)) :
    run h (loop pull call recover (n+1) pos) s = run h (finish recover (.ok ())) after := by
  simp [loop, run_bind, record, stop, proceed]

theorem callback_error_preserves_effects (h : Handler σ) (pull : Pull κ)
    (call : Val → Tree Val) (recover : Bool) (n : Nat) (pos tail : κ) (v : Val)
    (s polled after : σ) (reason : String)
    (record : run h (pull pos) s = (.ok (.ok (some (v,tail))), polled))
    (failure : run h (call v) polled = (.error reason, after)) :
    run h (loop pull call recover (n+1) pos) s = (.error reason, after) := by
  simp [loop, run_bind, record, failure]

end Risp.IOStream
