; Initial state relation for the straight-line shared-borrow machine.
; The risp checker instantiates each instruction and its mutated variants.
(set-logic ALL)
(define-sort Word () (_ BitVec 32))
(declare-const sh Int) (declare-const sn Int) (declare-const sd Bool)
(declare-const dh Int) (declare-const dn Int) (declare-const issued Bool)
(declare-const epoch Int) (declare-const stamp Int)
(declare-const root Word) (declare-const snapshot Word) (declare-const rhs Word)
(declare-const index Int) (declare-const liveAfter Bool)
(define-fun OK ((s Int) (n Int) (d Bool) (h Int) (m Int) (a Bool)
                (e Int) (q Int) (w Word) (v Word) (live Bool)) Bool
  (and (>= s 0) (>= n 0) (= s h) (= n m) (= d a)
       (>= e 0) (=> a (and (>= q 0) (<= q e)))
       (=> live (and a (= e q) (= w v)))))
