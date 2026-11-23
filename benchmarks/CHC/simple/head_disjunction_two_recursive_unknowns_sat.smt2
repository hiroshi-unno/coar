; Two unknowns in one clause's head (P(0) \/ Q(0)), each recursive, so no
; preprocessing resolves the disjunction away: the reduction of a constraint
; problem to least fixpoints, which needs at most one unknown per head, must refuse it.
; Satisfiable: P(x) <=> x >= 0, Q false.
(set-logic HORN)
(declare-fun P (Int) Bool)
(declare-fun Q (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (or (P x) (Q x)))))
(assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (Q x) (Q (- x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))
(assert (forall ((x Int)) (=> (and (Q x) (> x 0)) false)))
(check-sat)
