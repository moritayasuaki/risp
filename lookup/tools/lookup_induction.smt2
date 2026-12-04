; Structural induction obligations for the lookup model in lean/Lookup.lean.
; Key is an arbitrary nonempty equality sort; this includes string keys.
; Table is a finite inductive list of well-formed (key, unsigned 32-bit word) rows.
; Each check looks for a counterexample. All six answers should be unsat.
; Invoke directly using: z3 tools/lookup_induction.smt2
(set-option :timeout 8000)
(declare-sort Key 0)
(define-sort Word () (_ BitVec 32))
(declare-datatypes () ((Table empty (row (label Key) (payload Word) (rest Table)))
                       (Result missing (found (resultWord Word)))))
(define-fun-rec lookup ((q Key) (t Table)) Result
  (ite ((_ is empty) t) missing
       (ite (= (label t) q) (found (payload t)) (lookup q (rest t)))))
(define-fun-rec firstMatch ((q Key) (v Word) (t Table)) Bool
  (ite ((_ is empty) t) false
       (or (and (= (label t) q) (= (payload t) v))
           (and (distinct (label t) q) (firstMatch q v (rest t))))))
(define-fun-rec hasKey ((q Key) (t Table)) Bool
  (ite ((_ is empty) t) false
       (or (= (label t) q) (hasKey q (rest t)))))
(define-fun foundLaw ((q Key) (v Word) (t Table)) Bool
  (= (= (lookup q t) (found v)) (firstMatch q v t)))
(define-fun missingLaw ((q Key) (t Table)) Bool
  (= (= (lookup q t) missing) (not (hasKey q t))))
(declare-const q Key)
(declare-const k Key)
(declare-const w Word)
(declare-const v Word)
(declare-const xs Table)
; BEGIN OBLIGATIONS
; 1. found iff first match: empty table.
(push)
(assert (not (foundLaw q v empty)))
(check-sat)
(pop)
; 2. found iff first match: arbitrary additional row, assuming the tail law.
(push)
(assert (foundLaw q v xs))
(assert (not (foundLaw q v (row k w xs))))
(check-sat)
(pop)
; 3. missing iff key absent: empty table.
(push)
(assert (not (missingLaw q empty)))
(check-sat)
(pop)
; 4. missing iff key absent: arbitrary additional row, assuming the tail law.
(push)
(assert (missingLaw q xs))
(assert (not (missingLaw q (row k w xs))))
(check-sat)
(pop)
; 5. An earlier zero beats every later duplicate, independently of the suffix.
(push)
(assert (distinct (lookup q (row q #x00000000 (row q w xs))) (found #x00000000)))
(check-sat)
(pop)
; 6. Found zero and missing are distinct constructors.
(push)
(assert (= (found #x00000000) missing))
(check-sat)
(pop)
