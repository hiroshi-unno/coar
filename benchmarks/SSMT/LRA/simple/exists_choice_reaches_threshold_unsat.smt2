; For x in [0, 2] the event's probability is 3/5 when x >= 1 and 1/5 otherwise; the
; best choice reaches the threshold 3/5 exactly and does not exceed it: unsat.
(set-info :threshold (/ 3 5))
(assert (exists ((x Real)) (and (<= 0.0 x) (<= x 2.0) (random ((y (Uniform 0.0 5.0))) (or (and (>= x 1.0) (<= y 3.0)) (and (< x 1.0) (<= y 1.0)))))))
