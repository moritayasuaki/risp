import ContFront

/-! Read a reusable CPS relay from Risp source and link its checked declaration
with arbitrary targets, including closures holding ordinary captured data. -/
namespace Risp.ContinuationForward
open ContFront ContLinear IOCompiler

def sourceText := include_str "continuation-relay.risp"

def sourceRelay : Option (ContLinear.Decl true) :=
  (tables sourceText.toUTF8).toOption.bind fun (_,t) => t.cps.lookup "relay"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
theorem checked : sourceRelay = some ⟨[0], .forwardVia (.place 0 []) .nil⟩ := by
  unfold sourceRelay tables sourceText
  rw [IOReader.read_toUTF8]
  cbv

/-- For the actual source relay, allow the target handle and linked module to
vary. The observation covers the selected target's I/O, the resumption value,
and the final host state. Each prefix uses the incoming identity at most once
and every normal return records its single resumption. -/
theorem linked_relay (m : ContLinear.Module) (linked : m.cps "relay" = sourceRelay)
    (handle : Val) (depth token next : Nat) (live : token < next)
    (host : IOEffects.Handler σ) (world : σ) (control : ControlObserver σ := passive) :
    let interp := source m (IOCEK.invoke m.basis depth) (depth+1) true "relay" [handle]
    let native := nativeRun (lowerModule m) (IOCompiler.native (compileProgram m.basis) depth)
      (depth+1) true "relay" [handle]
    let r := observe host native token next world control
    r = observe host interp token next world control ∧ Forwarded token r := by
  rw [checked] at linked
  dsimp only
  simpa only [ContLinear.source, nativeRun, lowerModule, ContLinear.lookup, linked, Option.map_some,
    List.length_cons, List.length_nil, Nat.zero_add, BEq.rfl, if_true, List.zip_cons_cons,
    List.zip_nil_left] using
    indirect_forward m depth [(0,handle)] (.place 0 []) .nil token next live host world control

#print axioms linked_relay
end Risp.ContinuationForward
