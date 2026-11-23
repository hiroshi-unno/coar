; C389: x=3/2 yields probability8/15; current regional solver safely declines.
(assert (exists ((x Real)) (random ((y (Uniform 0.0 3.0))) (and (<= 0.0 x) (<= x 3.0) (or (<= y (/ 1.0 10.0)) (and (>= y x) (>= y (- 3.0 x)) (<= y 3.0)))))))
