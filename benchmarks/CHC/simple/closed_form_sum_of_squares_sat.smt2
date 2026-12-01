(set-logic HORN)
; P(x, v) is v = f(x) for f(x) = x * x + f(x - 1) above 0, 0 at or below 0: the sum of the first x
; squares, so 6 v = 2 x^3 + 3 x^2 + x for x >= 0 and the goal holds: sat.  The goal needs that closed
; form, a degree-3 polynomial fact about f that holds only by induction.
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (v Int)) (=> (and (<= x 0) (= v 0)) (P x v))))
(assert (forall ((x Int) (y Int) (r Int) (v Int))
  (=> (and (P y r) (>= x 1) (= y (- x 1)) (= v (+ (* x x) r))) (P x v))))
(assert (forall ((x Int) (v Int))
  (=> (and (P x v) (>= x 0) (not (= (* 6 v) (+ (* 2 x x x) (* 3 x x) x)))) false)))
(check-sat)
