import GraphAcceptance
import SpineMachine

namespace Risp.Core.Library
open Graph (passesFlow table_verdict checked_of_resolved)

set_option maxRecDepth 100000
set_option cbv.maxSteps 3000000
set_option maxHeartbeats 6000000

private theorem tag_graph : (Graph.verify image.program image.defs[0]).toBool = true := by
  rw [table_verdict]
  cbv

private theorem spine_graph : (Graph.verify image.program image.defs[1]).toBool = true := by
  rw [table_verdict]
  cbv

private theorem singleton_graph : (Graph.verify image.program image.defs[2]).toBool = true := by
  rw [table_verdict]
  cbv

theorem library_prepared : (Graph.prepare source.toUTF8).map (fun c => c.source.image) = .ok image := by
  apply checked_of_resolved source_image
  change ((Graph.verify image.program image.defs[0]).toBool &&
    ((Graph.verify image.program image.defs[1]).toBool &&
    ((Graph.verify image.program image.defs[2]).toBool && true))) = true
  rw [tag_graph,spine_graph,singleton_graph]
  rfl

/-- All three contracts start from the ownership-checked public preparation
    result for the shipped file. -/
theorem ready_library : ∃ c, Graph.prepare source.toUTF8 = .ok c ∧
    (∀ d : Risp.Host.HostDatum, d.valid = true →
      Returns c.source.image "spine" [.datum d] (.word (UInt32.ofNat (tailCount d)))) ∧
    (∀ d : Risp.Host.HostDatum, d.valid = true →
      Returns c.source.image "is-cons" [.datum d] (.boolean (outerCons d))) ∧
    (∀ s : String, Risp.CallMachine.validSymbol s = true →
      Returns c.source.image "singleton-symbol" [.symbol s] (.datum (.cons 2 (.sym 0 s) (.nil 1)))) := by
  have ready := library_prepared
  cases run : Graph.prepare source.toUTF8 with
  | error e => rw [run] at ready; contradiction
  | ok c =>
    rw [run] at ready
    have same : c.source.image = image := Except.ok.inj ready
    exact ⟨c,rfl,same ▸ spine_host,same ▸ tag_host,same ▸ singleton_host⟩

#print axioms ready_library
#print axioms library_prepared
end Risp.Core.Library
