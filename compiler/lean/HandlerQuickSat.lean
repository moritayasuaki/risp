import HandlerStringSearch

/-!
Fast positive witnesses. Try simple worlds and repair assignments from
equalities. Every candidate is checked against *all* original comparisons.
A miss gives no information and the decision procedure can continue.
-/
namespace Risp.HandlerGroup.Recompress
open Strings (Test Word Part World eval)

namespace Quick

private def checks (ts : List Test) (w : World) :=
  ts.all fun t => (eval w t.1 == eval w t.2.1) == t.2.2

private def ids (u : Word) := u.filterMap fun
  | .var i => some i
  | .text _ => none

private def literal (u : Word) := u.filterMap fun
  | .text c => some c
  | .var _ => none

/-- Bound the cost of materializing speculative words. These limits
apply only to guesses, never to the exhaustive search. -/
private def light (ts : List Test) (w : World) : Bool :=
  let weight (u : Word) := u.foldl (fun n p => n + match p with
    | .text _ => 1
    | .var i => (w[i]?.getD "").length) 0
  ts.foldl (fun n t => n + weight t.1 + weight t.2.1) 0 ≤ 16384

private def accepts (ts : List Test) (w : World) := light ts w && checks ts w

/-- With all other variables fixed, the length determines how much of
the target to take from the position of the first occurrence of i. -/
private def fill (w : World) (lhs rhs : Word) (i : Nat) : Option World := do
  let x := Part.var i
  guard (x ∉ rhs)
  let copies := lhs.count x
  let target := eval w rhs
  let other := (eval w (lhs.filter (· != x))).length
  guard (other ≤ target.length && (target.length - other) % copies == 0)
  let width := (target.length - other) / copies
  let start := (eval w (lhs.takeWhile (· != x))).length
  let value := String.ofList ((target.drop start).take width)
  let candidate := w.set i value
  if eval candidate lhs == target then some candidate else none

private def repair (ts : List Test) (reverse : Bool) (w : World) (t : Test) : World :=
  if !t.2.2 || !light ts w || eval w t.1 == eval w t.2.1 then w else
  let candidates := fun (x y : Word) =>
    let vs := (ids x).eraseDups
    (if reverse then vs.reverse else vs).take 4 |>.findSome? (fill w x y)
  let (u,v) := if reverse then (t.2.1,t.1) else (t.1,t.2.1)
  (candidates u v <|> candidates v u).getD w

private def improve (ts : List Test) (reverse : Bool) (w : World) : Option World := do
  let tests := if reverse then ts.reverse else ts
  let mut candidate := w
  for _ in [:min 5 ts.length] do
    let next := tests.foldl (repair ts reverse) candidate
    if candidate == next then break
    if accepts ts next then return next
    candidate := next
  none

private def attempt (ts : List Test) (w : World) : Option World :=
  if accepts ts w then some w
  else improve ts false w <|> improve ts true w

private def rotation (u v : List Char) : List (List Char) :=
  if u.length != v.length || u.length > 256 then [] else
  match (List.range (v.length+1)).find? (fun i => v.drop i ++ v.take i == u) with
  | none => []
  | some i => [v.take i]

private def cuts (xs : List Char) :=
  let n := xs.length
  [xs, xs.take (n/2), xs.drop (n/2)] ++
    ([1,2,3,4].flatMap fun i => [xs.take i, xs.drop (n-i), xs.drop i, xs.take (n-i)])

private def hints (t : Test) : List String :=
  let a := literal t.1
  let b := literal t.2.1
  ((rotation a b ++ rotation b a ++ cuts a ++ cuts b).filter (· != [])).map String.ofList

private def propose (ts : List Test) : Option World := do
  if checks ts [] then return []
  let vars := (ts.flatMap fun t => ids t.1 ++ ids t.2.1).eraseDups
  let n := vars.foldl (fun n i => max n (i+1)) 0
  guard (n ≤ 4096 && !vars.isEmpty)
  let slots := List.range n
  let blank := List.replicate n ""
  let copies := fun i => String.ofList (List.replicate i 'a')
  let seeds := [blank, slots.map (fun i => "v" ++ toString i),
    List.replicate n "a", slots.map (fun i => copies (1 + i%4)),
    slots.map (fun i => copies (3 - i%3))]
  if let some w := seeds.findSome? (attempt ts) then return w
  let words := ((ts.filter (·.2.2) |>.take 6).flatMap hints).eraseDups.take 24
  words.findSome? fun s =>
    attempt ts (List.replicate n s) <|>
      (vars.take 3).findSome? (fun i => attempt ts (blank.set i s))

end Quick

def quickSat (ts : List Test) : Bool :=
  match Quick.propose ts with
  | some w => Quick.checks ts w
  | none => false

theorem quickSat_sound {ts : List Test} (h : quickSat ts = true) :
    ∃ w, Strings.Satisfies w ts := by
  unfold quickSat at h
  split at h
  · rename_i w _
    refine ⟨w,?_⟩
    intro t ht
    have same := eq_of_beq (List.all_eq_true.mp h t ht)
    unfold Strings.Consistent
    rw [← same,beq_iff_eq]
  · contradiction

#print axioms quickSat_sound
end Risp.HandlerGroup.Recompress
