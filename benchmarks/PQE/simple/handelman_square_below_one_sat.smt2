; c - x^2 >= 0 on [0, 1] with c <= 1: only c = 1, certified by the degree-2
; Handelman products (1 - x) + x (1 - x) = 1 - x^2.
(declare-const c Real)
(assert (<= c 1))
(assert (forall ((x Real)) (=> (and (>= x 0) (<= x 1)) (>= (- c (* x x)) 0))))
(check-sat)
(get-model)
