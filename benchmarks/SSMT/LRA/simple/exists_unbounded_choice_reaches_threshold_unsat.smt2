; As exists_choice_reaches_threshold_unsat with x unbounded: the region x >= 1 is a ray
; whose every vertex has probability exactly 3/5 = the threshold: unsat.
(set-info :threshold (/ 3 5))
(assert (exists ((x Real)) (random ((y (Uniform 0.0 5.0))) (or (and (>= x 1.0) (<= y 3.0)) (and (< x 1.0) (<= y 1.0))))))
