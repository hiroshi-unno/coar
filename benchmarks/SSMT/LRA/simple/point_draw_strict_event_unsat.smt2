; Uniform(1, 1) is the point mass at 1, so the strict event y > 1 has probability 0, which is not
; above 1/2 (an interval reading that dropped strictness would give 1).  The expected output is unsat.
(assert (random ((y (Uniform 1.0 1.0))) (> y 1.0)))
