; A universal function applied inside a define-fun-rec body, and an unknown that depends on it:
; the clauses and the definition must read the same function.  cnt n c counts the indices
; 1..n at which w takes the value c; P holds where w misses c at index 1 (n = 1) or at indices
; 1 and 2 (n = 2), so cnt is 0 there.  Valid with P n c := (n = 1 /\ w 1 != c) \/
; (n = 2 /\ w 1 != c /\ w 2 != c); a definition that read its own copy of w would let cnt be
; positive and make the problem unsatisfiable.
(set-logic HORN)
(declare-forall-fun w (Int) Int)
(define-fun-rec cnt ((n Int) (c Int)) Int
  (ite (<= n 0) 0 (+ (cnt (- n 1) c) (ite (= (w n) c) 1 0))))
(declare-dep-exists-fun P (w) (Int Int) Bool)
(assert (forall ((n Int) (c Int)) (=> (and (= n 1) (not (= (w 1) c))) (P n c))))
(assert (forall ((n Int) (c Int)) (=> (and (= n 2) (not (= (w 1) c)) (not (= (w 2) c))) (P n c))))
(assert (forall ((n Int) (c Int)) (=> (and (P n c) (not (= (cnt n c) 0))) false)))
(check-sat)
