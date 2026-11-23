; Bounds that coincide at one outer value: y ~ Uniform(x, 1) is the point mass at 1 when x = 1.
; For 0 <= x < 1, P(y >= 1) = 0, so the universal player wins at any such x; the slice x = 1
; (probability 1 as a point mass) does not change the answer.  The expected output is unsat.
(assert (forall ((x Real)) (=> (and (<= 0.0 x) (<= x 1.0)) (random ((y (Uniform x 1.0))) (>= y 1.0)))))
