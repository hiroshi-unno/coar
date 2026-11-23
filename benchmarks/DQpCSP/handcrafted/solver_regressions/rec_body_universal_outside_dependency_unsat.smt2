; A recursive definition whose body reads a universal function f, applied in the bounds of an unknown p that does
; not depend on f.  p(x) must equal f(0) > 0 for every f, which no f-independent p does: unsatisfiable.  A definition
; of p read through the recursive function without seeing f would answer sat.
(set-logic HORN)
(declare-forall-fun f (Int) Int)
(define-fun-rec g ((n Int)) Bool (ite (<= n 0) (> (f 0) 0) (g (- n 1))))
(declare-dep-exists-fun p () (Int) Bool)
(assert (forall ((x Int)) (=> (g x) (p x))))
(assert (forall ((x Int)) (=> (p x) (g x))))
(check-sat)
