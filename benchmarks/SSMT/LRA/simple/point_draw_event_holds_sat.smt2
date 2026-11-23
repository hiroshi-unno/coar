; Uniform(1, 1) is the point mass at 1 (the limit of Uniform(1, b) as b tends to 1): y is 1 with
; probability 1, so the event y >= 1 has probability 1 > 1/2.  The expected output is sat.
(assert (random ((y (Uniform 1.0 1.0))) (>= y 1.0)))
