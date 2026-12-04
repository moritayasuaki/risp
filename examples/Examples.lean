import CoreReplay
import GraphAcceptance

namespace Risp.Examples
open Risp.Core
open Risp.Core.Graph (passesFlow checked_of_resolved table_verdict)
open Risp.Machine (initial run)
open Risp.Host (Input)
open Risp.CallMachine (Value Label)

/-- Includes the original bytes, so changing the example rechecks its theorem. -/
def incrementSource := include_str "increment.risp"

def incrementImage : Module := ⟨[
  ⟨"inc",⟨[],[⟨14,.owned,.word⟩],.word⟩,
    node (.prim .add) (.value .word) [
      node (.owner ⟨14,[]⟩ true) (.value .word) [],
      node (.literal (.word 1)) (.value .word) []]⟩],[]⟩

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 2000000

theorem increment_resolved :
    (Source.prepare incrementSource.toUTF8).map Source.Certificate.image = .ok incrementImage := by
  cbv

private theorem increment_flow : passesFlow incrementImage = true := by
  change (Graph.verify incrementImage.program _).toBool && true = true
  rw [table_verdict]
  cbv

theorem increment_checked :
    (Graph.prepare incrementSource.toUTF8).map (fun c => c.source.image) = .ok incrementImage :=
  checked_of_resolved increment_resolved increment_flow

def observe (source : String) (call : Label) (arguments : List Input) (fuel : Nat) :
    Except String Value := do
  let checked ← Graph.prepare source.toUTF8
  let m := checked.source.image
  run m fuel (← initial m call arguments)

theorem run_checked_image (prepared : (Graph.prepare source.toUTF8).map (fun c => c.source.image) = .ok m)
    (result : (initial m call args).bind (run m fuel) = answer) :
    observe source call args fuel = answer := by
  unfold observe
  cases e : Graph.prepare source.toUTF8 with
  | error msg => rw [e] at prepared; contradiction
  | ok cert =>
    rw [e] at prepared
    simp only [Except.map, Except.ok.injEq] at prepared
    subst m
    exact result

theorem increment_returns (n : UInt32) :
    observe incrementSource ⟨"inc",[]⟩ [.word n] 64 = .ok (.word (n+1)) := by
  apply run_checked_image increment_checked
  rfl

theorem increment_wraps : observe incrementSource ⟨"inc",[]⟩ [.word 4294967295] 64 = .ok (.word 0) :=
  increment_returns 4294967295

theorem budget_zero (n : UInt32) : observe incrementSource ⟨"inc",[]⟩ [.word n] 0 =
    .error "Limit(runtime)" := by
  apply run_checked_image increment_checked
  rfl

theorem wrong_argument (b : Bool) : observe incrementSource ⟨"inc",[]⟩ [.boolean b] 0 =
    .error "InterfaceError: invalid request" := by
  apply run_checked_image increment_checked
  rfl

#print axioms budget_zero
#print axioms wrong_argument
#print axioms increment_checked
#print axioms increment_returns
#print axioms increment_wraps
end Risp.Examples
