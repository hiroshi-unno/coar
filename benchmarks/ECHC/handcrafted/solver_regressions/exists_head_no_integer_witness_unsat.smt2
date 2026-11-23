; No integer y has 2y = 2x + 1, so the head existential is false at every x and
; the constraint is unsatisfiable.  Skolemised, the witness predicate F(x, y)
; has kind FN and occurs only as a premise; F := false (not total) would make
; every clause valid.  Expected: unsat.
(set-logic HORN)
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int)) (exists ((y Int)) (and (P x y) (= (* 2 y) (+ (* 2 x) 1))))))
(check-sat)
