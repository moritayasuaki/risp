import HandlerStringTerms

/-! Exercise the decision procedure itself, including paths for which
a rejection by the outer termination checker alone is ambiguous. -/
open Risp.HandlerGroup.Strings
open Risp.HandlerGroup.Recompress

private def x := variableText 0
private def y := variableText 1
private def z := variableText 2
private def word (xs : List String) := xs.foldl join (literal "")
private def text (s : String) : Word := s.toList.map Part.text

-- Only the full conjunction fixes the individual read values.
private def rotations : List Test :=
  [([.var 0, .var 1, .var 2], text "bcd", true),
   ([.var 1, .var 2, .var 0], text "cdb", true),
   ([.var 2, .var 0, .var 1], text "dbc", true)]
#guard !quickSat rotations
#guard !decideTests (fun s => boundedSat s 0) rotations
#guard decideTests (fun s => boundedSat s 1) rotations
#guard decideWords (fun _ => false) rotations
#guard feasible [(word [x,y,z], literal "bcd", true),
  (word [y,z,x], literal "cdb", true), (word [z,x,y], literal "dbc", true)]

-- Both mechanisms for unequal strings, including one empty tail.
#guard decideTests (fun s => boundedSat s 2) [(text "猫", text "猫犬", false)]
#guard decideTests (fun s => boundedSat s 2) [(text "猫", text "犬", false)]
#guard !decideTests (fun s => boundedSat s 2) [([.var 0], [.var 0], false)]
#guard feasible [(x,y,false), (x,literal "",false), (y,literal "",false)]

-- A repeated state after consuming a letter rules out the disagreement.
private def commute (s : String) (b : Bool) :=
  (join x (literal s), join (literal s) x, b)
#guard !feasible [commute "ab" true, commute "abab" false]
#guard feasible [commute "ab" true, commute "ba" false]

-- Comparison with the proved bound must leave large powers symbolic.
#guard !(limit 5000).enough 100000
#guard (Big.pow (.num 0) (.num 0)).enough 1
#guard !(Big.pow (.num 2) (.num 10)).enough 1023
#guard (Big.pow (.num 2) (.num 10)).enough 1024
