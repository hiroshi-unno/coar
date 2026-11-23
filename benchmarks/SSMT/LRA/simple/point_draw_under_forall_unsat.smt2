; A universal before a point draw: y is 2 with probability 1, and x = 0 makes x + y >= 3 fail, so for
; that x the probability is 0, not above 1/2.  The expected output is unsat.
(assert (forall ((x Real)) (=> (and (<= 0.0 x) (<= x 1.0)) (random ((y (Uniform 2.0 2.0))) (>= (+ x y) 3.0)))))
