import ContPoly

/-! A single checked generic relay serves every payload and answer type.
The proof reads both the open source signature and its erased control body. -/
namespace Risp.ContinuationPoly
open ContLinear ContPoly IOCompiler
open IOFront (Ty)

def sourceText := include_str "continuation-poly-relay.risp"

def sourceRelay : Option Scheme := do
  let (defs,t) ← (ContFront.tables sourceText.toUTF8).toOption
  ContPoly.load defs t.module "relay"

def relayParams (a r : Ty) := [Ty.fnTy [.contTy a r] r, .contTy a r]
def relayScheme : Scheme :=
  ⟨[("A", false), ("R", false)], relayParams (.param 0 false) (.param 1 false), .param 1 false,
   ⟨[0], .forwardVia (.place 0 []) .nil⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
theorem checked : sourceRelay = some relayScheme := by
  unfold sourceRelay ContFront.tables sourceText
  rw [IOReader.read_toUTF8]
  cbv

/-- Substitute arbitrary legal data types at the two positions of the
actual source declaration. Neither position requires Copy. -/
theorem instantiated (a r : Ty) (payload : a.dataType = true) (answer : r.dataType = true) :
    sourceRelay.map (fun s => s.instantiate [a,r]) =
      some (.ok ((relayParams a r, r), relayScheme.code)) := by
  rw [checked]
  simp [relayScheme, relayParams, Scheme.instantiate, IOFront.instantiateTypes, IOFront.validActuals,
    Ty.subst, payload, answer, pure, Except.pure, bind, Except.bind]

/-- Entering the relay has exactly the behavior of dispatching the selected
function with the current slot. In particular no transfer or I/O happens
between entry and the dispatch, regardless of the payload and answer. -/
theorem dispatch (m : ContLinear.Module) (linked : m.cps "relay" = sourceRelay.map Scheme.code)
    (handle : Val) (depth : Nat) :
    interpretedCPS m (depth+1) "relay" [handle] =
      applyValue (source m (IOCEK.invoke m.basis (depth+1)) depth true) handle [] := by
  rw [checked] at linked
  change m.cps "relay" = some ⟨[0], .forwardVia (.place 0 []) .nil⟩ at linked
  simp [interpretedCPS, ContLinear.source, ContLinear.lookup, linked, eval, sourceValue, sourceArgs,
    IOCompiler.lookup, project, liftIO]

theorem linked_relay (a r : Ty) (payload : a.dataType = true) (answer : r.dataType = true)
    (m : ContLinear.Module) (linked : m.cps "relay" = sourceRelay.map Scheme.code)
    (handle : Val) (depth token next : Nat) (live : token < next)
    (host : IOEffects.Handler σ) (world : σ) (control : ControlObserver σ := passive) :
    let native := observe host (compiledCPS m (depth+1) "relay" [handle]) token next world control
    sourceRelay.map (fun s => s.instantiate [a,r]) = some (.ok ((relayParams a r,r), relayScheme.code)) ∧
    native = observe host (interpretedCPS m (depth+1) "relay" [handle]) token next world control ∧
    native = observe host (applyValue (source m (IOCEK.invoke m.basis (depth+1)) depth true)
      handle []) token next world control ∧ Forwarded token native := by
  obtain ⟨eq, once⟩ := entry_reports m "relay" [handle] (depth+1) token next live host world control
  exact ⟨instantiated a r payload answer, eq,
    eq.trans (congrArg (fun b : Behavior true => observe host b token next world control)
      (dispatch m linked handle depth)), once⟩

/-- Represent a typed value in the erased evaluator. The left inverse makes
different payloads (or answers) distinguishable in the trace. -/
structure Encoding (α : Type) where
  pack : α → Val
  unpack : Val → Option α
  roundTrip (x : α) : unpack (pack x) = some x

/-- A caller-supplied continuation can decode a payload, perform I/O and
return an answer from a different carrier. A failed decode is observable. -/
def callback (payload : Encoding α) (run : α → IOEffects.Tree β) (answer : Encoding β)
    (v : Val) : Behavior false :=
  match payload.unpack v with
  | none => .failed "invalid resumption payload"
  | some x => liftIO (run x) (fun y => .done (answer.pack y))

theorem callback_payload (payload : Encoding α) (run : α → IOEffects.Tree β) (answer : Encoding β)
    (x : α) : callback payload run answer (payload.pack x) =
      liftIO (run x) (fun y => .done (answer.pack y)) := by
  rw [callback, payload.roundTrip]

/-- Equality extends through the waiting callback, including its I/O,
encoded answer and final host state. All allocated IDs satisfy Usage. -/
theorem callback_session (m : ContLinear.Module) (linked : m.cps "relay" = sourceRelay.map Scheme.code)
    (handle : Val) (depth site id : Nat) (payload : Encoding α) (run : α → IOEffects.Tree β)
    (answer : Encoding β) (host : IOEffects.Handler σ) (world : σ) (control : ControlObserver σ := passive) :
    let after := callback payload run answer
    let native := report host (.scope site (compiledCPS m (depth+1) "relay" [handle]) after) world control
    let interp := report host (.scope site (interpretedCPS m (depth+1) "relay" [handle]) after) world control
    let selected := applyValue (source m (IOCEK.invoke m.basis (depth+1)) depth true) handle []
    native = interp ∧ interp = report host (.scope site selected after) world control ∧ Usage id native := by
  simp only [same_call, dispatch m linked, true_and]
  exact closed_usage host _ world id control

#print axioms linked_relay
#print axioms callback_session
end Risp.ContinuationPoly
