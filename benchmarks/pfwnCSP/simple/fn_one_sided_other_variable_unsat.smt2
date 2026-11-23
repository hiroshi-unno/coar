; F has kind FN, so F(x, .) is non-empty; its element must equal every z, which
; is impossible.  Eliminating F by the existential over its result is correct
; only with z quantified inside: forall x. exists y. forall z. y = z (false);
; with z outside, forall x z. exists y. y = z is valid.  Expected: unsat.
(set-logic HORN)
(declare-fnp F (Int Int) Bool)
(assert (forall ((x Int) (y Int) (z Int)) (=> (F x y) (= y z))))
(check-sat)
