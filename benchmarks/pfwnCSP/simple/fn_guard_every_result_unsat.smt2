; Unsatisfiable.  One functional predicate P(x, y) (total and single-valued in y)
; and one clause:
;   P(x, y) => x > 0 \/ (y > x /\ y < 1)
; At x = 0 the negated pure part y <= 0 \/ y >= 1 holds for EVERY integer y, so
; the value y that totality gives P at x = 0 violates the clause: no total P
; satisfies it.  A refutation by totality is licensed exactly here, where the
; guard holds for every value of the result at the chosen value of the input.
; Twin: fn_guard_some_results_sat.smt2.  Expected: unsat.
(set-logic HORN)
(declare-fnp P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (P x y) (or (> x 0) (and (> y x) (< y 1))))))
(check-sat)
