; The declared threshold replaces the default one half: the event has probability 2/5,
; which exceeds 3/10 (sat) although it does not exceed 1/2 (the default would answer unsat).
(set-info :threshold 3/10)
(assert (random ((y (Uniform 0.0 5.0))) (<= y 2.0)))
