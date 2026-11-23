; Uniform(2, 1) has lower bound above upper bound: there is no such distribution, so the
; event has no probability and no verdict; the answer is unknown.
(assert (random ((y (Uniform 2.0 1.0))) (<= y 1.9)))
