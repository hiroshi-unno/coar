; The witness bundle's members satisfy the contract of WEIGHT (Y); EQ_ANY (X) has none.
; a = b = Int.
(define-fun x_eq ((x Int) (y Int)) Bool false)
(define-fun y_w ((y Int)) Int 0)
(assert (not (forall ((y Int)) (>= (y_w y) 0))))
(check-sat)
