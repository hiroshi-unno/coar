; For x in [0, 2] the event's probability is 3/5 when x >= 1 and 1/5 otherwise; the
; worst choice has probability 1/5, equal to the threshold, not above it: unsat.
(set-info :threshold (/ 1 5))
(assert (forall ((x Real)) (or (< x 0.0) (> x 2.0) (random ((y (Uniform 0.0 5.0))) (or (and (>= x 1.0) (<= y 3.0)) (and (< x 1.0) (<= y 1.0)))))))
