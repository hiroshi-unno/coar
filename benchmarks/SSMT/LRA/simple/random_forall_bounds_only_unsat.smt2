; C391: the outer variable is used only by the random distribution.
(assert (forall ((x Real)) (random ((y (Uniform x (+ x 1.0)))) (>= y 0.0))))
