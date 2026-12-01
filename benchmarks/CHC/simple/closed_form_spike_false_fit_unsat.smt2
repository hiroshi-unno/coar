(set-logic HORN)
; P(x, v) is v = f(x) for f(x) = x + f(x - 1) above 0, 0 at or below 0, except f(12) = 12 + f(11) + 100.
; f agrees with (x^2 + x) / 2 at 0 .. 11 but not at 12, so the goal's closed form for x >= 0 is false:
; unsat.  A guess that fits f on a few points of x >= 0 finds 2 v = x^2 + x there; recording it unproved
; would let the candidate v = f(x) pass the goal clause and answer sat.
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (v Int)) (=> (and (<= x 0) (= v 0)) (P x v))))
(assert (forall ((x Int) (y Int) (r Int) (v Int))
  (=> (and (P y r) (>= x 1) (not (= x 12)) (= y (- x 1)) (= v (+ x r))) (P x v))))
(assert (forall ((x Int) (y Int) (r Int) (v Int))
  (=> (and (P y r) (= x 12) (= y (- x 1)) (= v (+ x r 100))) (P x v))))
(assert (forall ((x Int) (v Int))
  (=> (and (P x v) (>= x 0) (not (= (* 2 v) (+ (* x x) x)))) false)))
(check-sat)
