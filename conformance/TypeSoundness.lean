import TypeSoundness

/-! Exercise the ordinary value evaluator on source accepted by both the
structural and ownership checks. Check concrete answers as well as timeouts. -/
open Risp.Core Risp.Core.Sound

private def source := "
(view second (a) ((p (ref-mut a (Pair U32 U32)))) (ref-mut a U32) (project p 1))
(def update () () U32
  (begin
    (let-mut p (Pair U32 U32) (pair 0 5))
    (replace-place (field p 0) 10)
    (borrow r (via second) p)
    (write-ref r (add (load r) 1))
    (let n U32 (load r))
    (add (field p 0) (add n (field p 1)))))

(def total () ((shared d Datum)) U32
  (match-ref d
    (nil 0) (bool (b) (if b 1 0)) (num (n) n) (sym (s) 0)
    (cons (h t) (add (total (reborrow h)) (total (reborrow t))))))
(def inspect () () U32
  (begin
    (let xs Datum (quote (#t 2 4)))
    (let n U32 (total (share xs)))
    (match-datum xs
      (nil 0) (bool (b) 0) (num (x) 0) (sym (s) 0)
      (cons (h t) (add n (total (share t)))))))

(def copy-id ((A Copy)) ((x A)) A (begin (drop x) x))
(def relay ((A Copy)) ((x A)) A (invoke (fn-val copy-id A) x))
(def spin () () U32 (spin))
(def choose () ((fast Bool)) U32 (if fast ((inst relay U32) 42) (spin)))"

/-- Compare public calls with the ordinary machine, including host encoding. -/
private def checkCall (m : Graph.CheckedModule) (name : String) (xs : List Risp.Host.Input)
    (depth : Nat) (expected : Risp.Host.Input) : IO Unit := do
  let key : Risp.CallMachine.Label := ⟨name,[]⟩
  let .ok answer ← IO.ofExcept (execute source.toUTF8 key xs depth)
    | throw <| IO.userError s!"{name} did not return"
  let start ← IO.ofExcept (Risp.Machine.initial m.source.image key xs)
  let actual ← IO.ofExcept (Risp.Machine.run m.source.image 4096 start)
  unless Risp.Host.encode answer == some expected && Risp.Host.encode actual == some expected do
    throw <| IO.userError s!"{name} returned an unexpected value"

def main : IO Unit := do
  let m ← IO.ofExcept (Graph.prepare source.toUTF8)
  checkCall m "update" [] 1 (.word 22)
  checkCall m "inspect" [] 8 (.word 13)
  checkCall m "choose" [.boolean true] 3 (.word 42)
  checkCall m "total" [.datum (.cons (.word 11) (.word 20))] 2 (.word 31)
  let choose := fun depth fast => run m.source.image depth ⟨"choose",[]⟩ [.boolean fast]
  let .timeout := choose 2 true | throw <| IO.userError "indirect call ignored depth"
  let .timeout := choose 8 false | throw <| IO.userError "recursive call did not time out"
  let .error _ := execute source.toUTF8 ⟨"choose",[]⟩ [.word 0] 3
    | throw <| IO.userError "host accepted a word in place of a boolean"
  let .fault := run m.source.image 3 ⟨"choose",[]⟩ [.word 0]
    | throw <| IO.userError "unchecked branch failed to distinguish a fault"
  let moved := "(def bad () ((x Datum)) (Pair Datum Datum) (pair x x))".toUTF8
  let .ok _ := Source.prepare moved | throw <| IO.userError "move example is ill-typed structurally"
  let .error _ := Graph.prepare moved | throw <| IO.userError "ownership allowed a second move"
  IO.println "Checked core results for views, datum matches, generic calls and recursion."
