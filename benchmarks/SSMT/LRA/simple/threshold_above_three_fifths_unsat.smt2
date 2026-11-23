; The declared threshold replaces the default one half: the event has probability 3/5,
; which does not exceed 7/10 (unsat) although it exceeds 1/2 (the default would answer sat).
(set-info :threshold (/ 7 10))
(assert (random ((y (Uniform 0.0 5.0))) (<= y 3.0)))
