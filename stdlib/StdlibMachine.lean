import CoreReplay

namespace Risp.Core.Library
open Risp.Machine (State Task Operand Context)

open Risp.Stdlib (Datum consTag)

private def val (op : Op) (t : Ty) (xs : List Term := []) := node op (.value t) xs
private def num (n : UInt32) := val (.literal (.word n)) .word
private def boolean (b : Bool) := val (.literal (.bool b)) .bool

def tagBody := val (.inspect ⟨75,88,101,119,121⟩ (some 25) .bool) .bool
  [boolean false,boolean false,boolean false,boolean false,boolean true]

def spineBody := val (.inspect ⟨202,214,226,243,245⟩ (some 154) .word) .word
  [num 0,num 0,num 0,num 0,val (.prim .add) .word
    [num 1,val (.call "spine" []) .word [node (.reborrow 245) (.descriptor .datum) []]]]

def singletonBody := val (.prim .cons) .datum [val (.prim .toSymDatum) .datum
    [val (.owner ⟨308,[]⟩ true) .symbol],val (.literal (.quoted .nil)) .datum]

def image : Module := ⟨[
  ⟨"is-cons",⟨[],[⟨25,.shared,.datum⟩],.bool⟩,tagBody⟩,
  ⟨"spine",⟨[],[⟨154,.shared,.datum⟩],.word⟩,spineBody⟩,
  ⟨"singleton-symbol",⟨[],[⟨308,.owned,.symbol⟩],.datum⟩,singletonBody⟩],[]⟩

def source := include_str "core.risp"

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem image_typed : image.valid = true := by decide


set_option cbv.maxSteps 1000000 in
/-- Preparing these exact shipped bytes yields this checked machine image,
    including the lexical binder offsets used by the body execution theorems. -/
theorem source_image : (Source.prepare source.toUTF8).map Source.Certificate.image = .ok image := by cbv

private def singletonStart (s : String) : State :=
  { store := [(0,.value (.symbol s))],nextRoot := 1,operands := [.value (.symbol s)],
    work := [.charge .hostActual,.dispatch (some ⟨"singleton-symbol",[]⟩) 1,.leave [0]] }

theorem singleton_exec (s : String) :
    Risp.Machine.run image 64 (singletonStart s) =
      .ok (.datum (.cons 2 (.sym 0 s) (.nil 1))) := by rfl

private def sharedState (d : Datum) (args : List Operand) (ops : List Task) (n a k : Nat) : State :=
  {store := [(0,.value (.datum d))], nextRoot := n, nextActivation := a, nextToken := k,
   operands := args, work := ops}

private def readCtx (id : Nat) (selector : List Bool) (a : Nat) : Context :=
  ⟨[(id,.handle ⟨0,[],selector⟩ false)],[],a⟩

private def inArm (id : Nat) (whole : Datum) (expr : Term) (p : List Bool) (args : List Operand)
    (a k : Nat) := sharedState whole args [.eval (readCtx id p a) expr] 1 (a+1) k

private def ending (whole : Datum) (args : List Operand) (n a k : Nat) := sharedState whole args [] n a k


private def finish : Nat → State → Option State
  | 0, s => if s.work.isEmpty then some s else none
  | n+1, s => if s.work.isEmpty then some s else do
      let t ← (Risp.Machine.transition image s).toOption
      finish n t

private theorem path_of_finish (n : Nat) {s t : State} (done : finish n s = some t) :
    Risp.Machine.Canonical.Path image s t := by
  induction n generalizing s with
  | zero => simp only [finish] at done; split at done <;> simp_all
            subst t; exact .refl
  | succ n ih =>
    simp only [finish] at done
    split at done
    · simp at done; subst t; exact .refl
    · cases e : Risp.Machine.transition image s with
      | error err => simp [e,Except.toOption] at done
      | ok next => exact .next e (ih (by simpa [e,Except.toOption] using done))

/-- The tag test leaves its shared backing tree available to the caller. -/
theorem tag_exec (d : Datum) (args : List Operand) (a k : Nat) :
    ∃ n, Risp.Machine.Canonical.Path image (inArm 25 d tagBody [] args a k)
      (ending d (.value (.boolean (consTag d))::args) n (a+1) k) := by
  cases d <;> exact ⟨_,path_of_finish 12 rfl⟩
#print axioms source_image
#print axioms image_typed
#print axioms singleton_exec
#print axioms tag_exec

end Risp.Core.Library
