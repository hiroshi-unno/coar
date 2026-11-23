; The witness bundle's members satisfy the contracts of STEP (X) and STEP_PRESERVED (Y):
; the negation of their conjunction is unsat.  t = Int for both.
(define-fun x_init ((k Int)) Int 0)
(define-fun x_step ((s Int)) Int s)
(define-fun x_good ((s Int)) Bool true)
(define-fun y_init ((k Int)) Int 0)
(define-fun y_step ((s Int)) Int s)
(define-fun y_good ((s Int)) Bool (= s 1))
(assert (not (and
  (and (forall ((k Int)) (x_good (x_init k))) (forall ((s Int)) (=> (x_good s) (x_good (x_step s)))))
  (forall ((s Int)) (=> (y_good s) (y_good (y_step s)))))))
(check-sat)
