; The witness bundle's members satisfy the contracts of INC (X) and BOUNDED_BELOW (Y).
(define-fun x_f ((x Int)) Int (+ x 1))
(define-fun y_g ((x Int)) Int (- 1))
(assert (not (and
  (forall ((x Int)) (> (x_f x) x))
  (forall ((x Int)) (>= (y_g x) (- 1))))))
(check-sat)
