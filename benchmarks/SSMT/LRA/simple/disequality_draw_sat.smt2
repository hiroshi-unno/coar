; y ~ U(0, 5) misses the point 3 with probability 1 > 99/100: sat.
(set-info :threshold (/ 99 100))
(assert (random ((y (Uniform 0.0 5.0))) (not (= y 3.0))))
