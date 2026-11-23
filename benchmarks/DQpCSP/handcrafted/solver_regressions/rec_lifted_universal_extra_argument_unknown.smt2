; A recursive definition g whose body reads the universal function f, applied with one argument more than it was
; written with.  The reader passes f to g internally (closure conversion), so the converted g takes two arguments;
; an application written with that converted arity must be refused as ill-formed, not read with its extra argument
; standing in for f.  Expected: a reader refusal ("g is applied to 2 argument(s) but its definition takes 1").
(set-logic HORN)
(declare-forall-fun f (Int) Int)
(define-fun-rec g ((n Int)) Bool (ite (<= n 0) (> (f 0) 0) (g (- n 1))))
(declare-dep-exists-fun p () (Int) Bool)
(assert (forall ((x Int)) (=> (g x 0) (p x))))
(assert (forall ((x Int)) (=> (p x) (g x 0))))
(check-sat)
