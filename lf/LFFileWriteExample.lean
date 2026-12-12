import LFFileWriteFactory

/-! Check both file contracts against the original risp program. A change to
either operand (including a reversed parameter position in a lifted callback)
invalidates the corresponding source equality. -/
namespace Risp.FileWriteExample
open FileWrite

def sourceText := include_str "file-write.risp"
def nameAt (dir name : UInt32) : Text := .cat (.arg dir) (.cat (.str "/") (.arg name))
def noteBody : Text := .cat (.str "note: ") (.arg 0)
def callbackBody : Text := .cat (.arg 1) (.arg 3)

private def visible := ["save-note", "note-writer"]
private def observed := (IOFront.prepare sourceText.toUTF8).toOption.map fun m =>
  (FileWrite.ruleType m visible (proofKey "save-note"),
   FileWriteFactory.ruleType m visible (proofKey "note-writer"))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 12000000 in
private theorem checked_source : observed = some
    (some (claim "save-note" (nameAt 1 2) noteBody),
     some (claim "note-writer" (nameAt 0 2) callbackBody)) := by
  unfold observed sourceText IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

theorem shipped_contracts : ∃ m, IOFront.prepare sourceText.toUTF8 = .ok m ∧
    FileWrite.Writes m "save-note" (nameAt 1 2) noteBody ∧
    ∃ plan, FileWriteFactory.Behavior m "note-writer" (nameAt 0 2) callbackBody plan := by
  have h := checked_source
  unfold observed at h
  cases hm : IOFront.prepare sourceText.toUTF8 with
  | error msg =>
    rw [hm] at h
    change none = some _ at h
    cases h
  | ok m =>
    rw [hm] at h
    have heq := Option.some.inj h
    simp only [Prod.mk.injEq] at heq
    exact ⟨m,rfl,(FileWrite.ruleType_sound heq.1).2,(FileWriteFactory.ruleType_sound heq.2).2⟩

#print axioms shipped_contracts
end Risp.FileWriteExample
