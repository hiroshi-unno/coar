; P(y = 3 or y <= 1) = 0 + 1/5 for y ~ U(0, 5), above 1/10: sat.
(set-info :threshold (/ 1 10))
(assert (random ((y (Uniform 0.0 5.0))) (or (= y 3.0) (<= y 1.0))))
