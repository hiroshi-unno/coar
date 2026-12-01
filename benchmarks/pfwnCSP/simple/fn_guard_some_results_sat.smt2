; Satisfiable.  One functional predicate P(x, y) (total and single-valued in y)
; and one clause:
;   P(x, y) => x > 0 \/ (y > x /\ y < 2)
; A solution: P(x, y) := (y = x + 1); for x <= 0, x + 1 > x and x + 1 < 2.
; At x = 0 the negated pure part y <= 0 \/ y >= 2 holds for SOME results y (0, 2)
; but not for y = 1, so totality refutes nothing: a refutation that asked only
; whether the guard holds for some result would print unsat on a satisfiable
; problem.  Twin: fn_guard_every_result_unsat.smt2.  Expected: sat.
(set-logic HORN)
(declare-fnp P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (P x y) (or (> x 0) (and (> y x) (< y 2))))))
(check-sat)
