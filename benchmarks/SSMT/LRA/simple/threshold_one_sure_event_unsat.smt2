; The event holds for every draw, so its probability is exactly 1, which does not
; exceed the threshold 1: unsat.
(set-info :threshold 1.0)
(assert (random ((y (Uniform 0.0 5.0))) (<= y 5.0)))
