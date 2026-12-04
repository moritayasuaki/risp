; Each check refutes a counterexample to one named induction obligation.
(set-option :timeout 5000)
(declare-datatypes ((Tree 0) (Forest 0))
  (((node (children Forest)))
   ((nil) (cons (first Tree) (rest Forest)))))

(define-fun max2 ((a Int) (b Int)) Int (ite (>= a b) a b))
(define-funs-rec
  ((height ((t Tree)) Int)
   (maximum ((fs Forest)) Int))
  ((+ 1 (maximum (children t)))
   (match fs ((nil 0) ((cons t ts) (max2 (height t) (maximum ts)))))))

; run and all are meaningful at nonnegative fuel. all(nil, 0) succeeds.
(define-funs-rec
  ((run ((t Tree) (k Int)) Bool)
   (all-run ((fs Forest) (k Int)) Bool))
  ((and (> k 0) (all-run (children t) (- k 1)))
   (match fs ((nil true) ((cons t ts) (and (run t k) (all-run ts k)))))))

(declare-const k Int)
(declare-const larger Int)
(declare-const t Tree)
(declare-const fs Forest)
(assert (>= k 0))

; Range and threshold are proved together by structural induction on Tree/Forest.
; obligation: nil-range-and-threshold
(push)
(assert (not (and (>= (maximum nil) 0) (= (all-run nil k) (>= k (maximum nil))))))
(check-sat)
(pop)

; obligation: node-range-and-threshold-at-zero
(push)
(assert (= k 0))
(assert (>= (maximum fs) 0))
(assert (not (and (>= (height (node fs)) 1)
                  (= (run (node fs) k) (>= k (height (node fs)))))))
(check-sat)
(pop)

; obligation: node-range-and-threshold-at-positive-fuel
(push)
(assert (> k 0))
(assert (>= (maximum fs) 0))
(assert (= (all-run fs (- k 1)) (>= (- k 1) (maximum fs))))
(assert (not (and (>= (height (node fs)) 1)
                  (= (run (node fs) k) (>= k (height (node fs)))))))
(check-sat)
(pop)

; obligation: cons-range-and-threshold
(push)
(assert (>= (height t) 1))
(assert (>= (maximum fs) 0))
(assert (= (run t k) (>= k (height t))))
(assert (= (all-run fs k) (>= k (maximum fs))))
(assert (not (and (>= (maximum (cons t fs)) 0)
                  (= (all-run (cons t fs) k) (>= k (maximum (cons t fs)))))))
(check-sat)
(pop)

; Corollaries use the threshold theorem at the two indicated nonnegative bounds.
; obligation: node-monotone
(push)
(assert (>= larger k))
(assert (= (run t k) (>= k (height t))))
(assert (= (run t larger) (>= larger (height t))))
(assert (and (run t k) (not (run t larger))))
(check-sat)
(pop)

; obligation: forest-monotone
(push)
(assert (>= larger k))
(assert (= (all-run fs k) (>= k (maximum fs))))
(assert (= (all-run fs larger) (>= larger (maximum fs))))
(assert (and (all-run fs k) (not (all-run fs larger))))
(check-sat)
(pop)

; Closed witnesses for boundary sensitivity. Each is also a mutation control.
; obligation: shared-sibling-counterexample
(push)
(define-fun leaf () Tree (node nil))
(define-fun two-leaves () Tree (node (cons leaf (cons leaf nil))))
(assert (not (run two-leaves 2)))
(check-sat)
(pop)

; obligation: missing-charge-counterexample
(push)
(define-fun one-leaf () Tree (node (cons (node nil) nil)))
(assert (run one-leaf 1))
(check-sat)
(pop)
