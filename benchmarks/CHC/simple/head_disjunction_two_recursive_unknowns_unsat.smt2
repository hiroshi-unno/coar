; Two unknowns in one clause's head (P(0) \/ Q(0)), each recursive, so no
; preprocessing resolves the disjunction away: the reduction of a constraint
; problem to least fixpoints, which needs at most one unknown per head, must refuse it.
; Unsatisfiable: P(0) reaches P(6) and Q(0) reaches Q(-6), both excluded.
(set-logic HORN)
(declare-fun P (Int) Bool)
(declare-fun Q (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (or (P x) (Q x)))))
(assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (Q x) (Q (- x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (> x 5)) false)))
(assert (forall ((x Int)) (=> (and (Q x) (< x (- 5))) false)))
(check-sat)
