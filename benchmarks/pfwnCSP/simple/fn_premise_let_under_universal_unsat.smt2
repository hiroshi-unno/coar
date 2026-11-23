; Unsatisfiable twin of fn_premise_let_under_universal_sat.smt2: the same
; let-bound Boolean b = (y > x /\ y <= t), but every disjunct that could hold at
; t = x + 1 conjoins b with y < x or x >= y, which b contradicts, so the clause
;   P(x, y) => forall t. t < x + 1 \/ (b /\ y < x) \/ (b /\ x >= y)
; fails at t = x + 1 for every total P.  Refuted by reading P as a function,
; with the let eliminated inside the universal block.  Expected: unsat.
(set-logic HORN)
(declare-fnp P (Int Int) Bool)
(assert (forall ((x Int) (y Int) (t Int)) (=> (P x y) (let ((b (and (> y x) (<= y t)))) (or (< t (+ x 1)) (and b (< y x)) (and b (>= x y)))))))
(check-sat)
