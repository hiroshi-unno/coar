; Bounds that coincide where the outer variable is pinned: x = 1 is forced, so y ~ Uniform(x, 1) is
; the point mass at 1 and P(y >= 1) = 1 > 1/2.  The expected output is sat; an interval measure,
; which gives the width-0 interval probability 0, would answer unsat.
(assert (exists ((x Real)) (and (>= x 1.0) (<= x 1.0) (random ((y (Uniform x 1.0))) (>= y 1.0)))))
