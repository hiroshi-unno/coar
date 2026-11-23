; Bounds that coincide at one outer value: y ~ Uniform(0, x) is the point mass at 0 when x = 0.
; At x = 0, P(y <= 1/2) = 1; for 0 < x <= 1, P(y <= 1/2) = min(1, 1/(2x)), which is 1/2 at x = 1,
; not above the threshold 1/2.  The universal player picks x = 1, so the expected output is unsat,
; whether the slice x = 0 is read as the point mass (1) or as probability 0.
(assert (forall ((x Real)) (=> (and (<= 0.0 x) (<= x 1.0)) (random ((y (Uniform 0.0 x))) (<= y 0.5)))))
