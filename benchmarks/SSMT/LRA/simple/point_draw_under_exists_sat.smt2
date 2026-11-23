; An existential before a point draw: y is 2 with probability 1, so choosing x = 1 makes x + y >= 3
; hold with probability 1 > 1/2.  The expected output is sat.
(assert (exists ((x Real)) (and (<= 0.0 x) (<= x 1.0) (random ((y (Uniform 2.0 2.0))) (>= (+ x y) 3.0)))))
