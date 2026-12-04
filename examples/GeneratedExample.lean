import Examples

namespace Risp.Examples.Generated
open Risp.Core
open Risp.Examples
open Risp.Core.Graph (passesFlow table_verdict checked_of_resolved)

def residual := include_str "generated-inc.residual.risp"

private def word (op : Op) (xs : List Term := []) := node op (.value .word) xs

def lifted : Definition :=
  ⟨"__risp_stage_2", ⟨[],[],.word⟩, word (.literal (.word 1))⟩
def template : Definition :=
  ⟨"__risp_stage_3", ⟨[],[⟨58,.owned,.word⟩],.word⟩,
    word (.prim .add) [word (.owner ⟨58,[]⟩ true), word (.call lifted.label [])]⟩
def exported : Definition :=
  ⟨"inc", ⟨[],[⟨110,.owned,.word⟩],.word⟩,
    word (.call template.label []) [word (.owner ⟨110,[]⟩ true)]⟩
def image : Module := ⟨[lifted,template,exported],[]⟩

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option cbv.maxSteps 2000000

private theorem resolved : (Source.prepare residual.toUTF8).map Source.Certificate.image = .ok image := by cbv

private theorem lifted_flow : (Graph.verify image.program lifted).toBool = true := by rw [table_verdict]; cbv
private theorem template_flow : (Graph.verify image.program template).toBool = true := by rw [table_verdict]; cbv
private theorem exported_flow : (Graph.verify image.program exported).toBool = true := by rw [table_verdict]; cbv

theorem prepared : (Graph.prepare residual.toUTF8).map (fun c => c.source.image) = .ok image := by
  apply checked_of_resolved resolved
  change ((Graph.verify image.program lifted).toBool && ((Graph.verify image.program template).toBool &&
    ((Graph.verify image.program exported).toBool && true))) = true
  rw [lifted_flow,template_flow,exported_flow]
  rfl

/-- Execute the public wrapper, its generated template and the captured nullary
    helper through caller cleanup, for every input word. -/
theorem returns (n : UInt32) :
    observe residual ⟨"inc",[]⟩ [.word n] 96 = .ok (.word (n+1)) := by
  apply run_checked_image prepared
  rfl

#print axioms prepared
#print axioms returns
end Risp.Examples.Generated
