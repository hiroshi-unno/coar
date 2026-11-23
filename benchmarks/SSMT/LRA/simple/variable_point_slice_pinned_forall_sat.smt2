; Bounds that coincide at one value of a universal: y ~ Uniform(x, 1) is the point mass at 1 at
; x = 1.  For x <> 1 the implication's premise fails and the event holds with probability 1; at
; x = 1, P(y >= 1) = 1 as a point mass.  Every x gives 1 > 1/2, so the expected output is sat; an
; interval measure, which gives the slice x = 1 probability 0, would answer unsat.
(assert (forall ((x Real)) (=> (and (>= x 1.0) (<= x 1.0)) (random ((y (Uniform x 1.0))) (>= y 1.0)))))
