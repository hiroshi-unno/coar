; The witness bundle's members satisfy the contracts of WEIGHT (X) and COST_AT_MOST_ONE (Y).  a = b = Int.
(define-fun x_w ((x Int)) Int 0)
(define-fun y_c ((y Int)) Int 1)
(assert (not (and
  (forall ((x Int)) (>= (x_w x) 0))
  (forall ((y Int)) (<= (y_c y) 1)))))
(check-sat)
