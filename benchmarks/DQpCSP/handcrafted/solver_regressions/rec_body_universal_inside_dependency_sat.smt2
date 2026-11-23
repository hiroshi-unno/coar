; A recursive definition whose body reads a universal function f, applied in the bounds of an unknown p that depends
; on f: p(x) := f(0) > 0 is a solution.
(set-logic HORN)
(declare-forall-fun f (Int) Int)
(define-fun-rec g ((n Int)) Bool (ite (<= n 0) (> (f 0) 0) (g (- n 1))))
(declare-dep-exists-fun p (f) (Int) Bool)
(assert (forall ((x Int)) (=> (g x) (p x))))
(assert (forall ((x Int)) (=> (p x) (g x))))
(check-sat)
