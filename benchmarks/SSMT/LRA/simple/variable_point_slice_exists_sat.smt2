; Bounds that coincide at one outer value: y ~ Uniform(x, 1) is the point mass at 1 when x = 1 and
; has a density elsewhere.  For x < 1, P(y >= 1) = 0; at x = 1 the draw is the point mass at 1, so
; P(y >= 1) = 1 > 1/2.  The existential player picks x = 1, so the expected output is sat (reading
; the slice x = 1 as probability 0, as an interval measure would, gives unsat).
(assert (exists ((x Real)) (and (<= 0.0 x) (<= x 1.0) (random ((y (Uniform x 1.0))) (>= y 1.0)))))
