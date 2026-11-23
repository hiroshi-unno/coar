; As rec_lifted_universal_extra_argument_unknown, with an Int-valued definition applied in term position: h reads
; the universal function f, so the reader passes f to h internally; an application written with the converted
; arity must be refused.  Expected: a reader refusal ("h is applied to 2 argument(s) but its definition takes 1").
(set-logic HORN)
(declare-forall-fun f (Int) Int)
(define-fun-rec h ((n Int)) Int (ite (<= n 0) (f 0) (h (- n 1))))
(declare-dep-exists-fun p (f) (Int) Bool)
(assert (forall ((x Int)) (=> (> (h x 0) 0) (p x))))
(check-sat)
