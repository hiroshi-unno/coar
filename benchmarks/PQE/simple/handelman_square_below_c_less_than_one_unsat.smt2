; c - x^2 >= 0 on [0, 1] with c < 1: no solution (x = 1).  The conclusion is
; not affine in x, so a missing certificate at a fixed degree is no proof:
; the answer must be unknown, never sat and never unsat.
(declare-const c Real)
(assert (< c 1))
(assert (forall ((x Real)) (=> (and (>= x 0) (<= x 1)) (>= (- c (* x x)) 0))))
(check-sat)
(get-model)
