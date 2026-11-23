; c * x >= 1 for every x >= 0 fails at x = 0 whatever c is: no solution.
; A solver complete only up to a degree may answer unknown, never sat.
(declare-const c Real)
(assert (forall ((x Real)) (=> (>= x 0) (>= (* c x) 1))))
(check-sat)
(get-model)
