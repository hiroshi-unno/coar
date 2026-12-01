(set-logic HORN)
; P(x, v) is v = f(x) for f(x) = x * x at or below 9 and f(x) = f(x - 10) + 1 above 9.
; f agrees with x^2 at every point up to 9 but f(10) = 1, so the goal's closed form v = x^2 for x >= 0 is
; false: unsat, refuted by the two-step derivation P(0, 0), P(10, 1).  A guess that fits f on the first ten
; points of x >= 0 (or of the unbounded region) finds v = x^2 there; recording it unproved would let the
; candidate v = f(x) pass the goal clause and answer sat.
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (v Int)) (=> (and (<= x 9) (= v (* x x))) (P x v))))
(assert (forall ((x Int) (y Int) (r Int) (v Int))
  (=> (and (P y r) (>= x 10) (= y (- x 10)) (= v (+ r 1))) (P x v))))
(assert (forall ((x Int) (v Int))
  (=> (and (P x v) (>= x 0) (not (= v (* x x)))) false)))
(check-sat)
