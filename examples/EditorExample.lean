import Examples
import EditorWire
import Lean.Data.Json.Elab

namespace Risp.Examples
open Lean Risp.Editor.Wire

private def document := json% {
  "schema": "risp-draft/1", "document": "314ec96d-b5db-4e61-8dbf-23859b7fa8de",
  "revision": 0, "next_hole": 1,
  "forms": [["def","inc",[],[["x","U32"]],"U32",{"hole":"expr","id":0}]] }
private def completion := json% {
  "operation":"give","id":0,"sort":"expr","fragment":["add","x","1"] }

-- Read the distributed JSON spelling through the same Lean JSON parser as the command.
#guard (Json.parse (include_str "edit-increment.json")).toOption == some document

def completedText : Except String Json := do
  let changed ← edit 256 (document.mergeObj completion)
  sourceText 256 (← changed.getObjVal? "forms")

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem given_increment : completedText = .ok (.str incrementSource) := by cbv

private theorem consumeText {α : Type} (producer : Except String Json) (text : String)
    (consumer : String → Except String α) (answer : Except String α)
    (made : producer = .ok (.str text)) (done : consumer text = answer) :
    producer.bind (fun j => j.getStr?.bind consumer) = answer := by
  rw [made]
  exact done

/-- Editing this draft and preparing its emitted bytes gives wrapping addition
    for every word, including the largest input. -/
theorem edited_increment_runs (n : UInt32) :
    (completedText.bind fun j => j.getStr?.bind fun text =>
      observe text ⟨"inc",[]⟩ [.word n] 64) = .ok (.word (n+1)) :=
  consumeText completedText incrementSource (fun text => observe text ⟨"inc",[]⟩ [.word n] 64)
    (.ok (.word (n+1))) given_increment (increment_returns n)

#print axioms given_increment
#print axioms edited_increment_runs
end Risp.Examples
