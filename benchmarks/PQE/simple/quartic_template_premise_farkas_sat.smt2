; A premise of degree 4 in x under a conclusion of degree 4: x^4 + 1 = 1 * (x^4 - c) + (1 + c), so
; Farkas's form (each premise atom with a constant multiplier) certifies it for every c >= -1.
(declare-const c Real)
(assert (forall ((x Real)) (=> (>= (- (* x x x x) c) 0) (>= (+ (* x x x x) 1) 0))))
(check-sat)
(get-model)
