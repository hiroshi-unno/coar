; Satisfiable.  One functional predicate P(x, y) and one clause whose pure part
; binds a Boolean with a let and reads it twice:
;   P(x, y) => forall t. let b = (y > x /\ y <= t) in (t < x + 1 \/ b \/ (b /\ (x >= y \/ t > y)))
; A solution: P(x, y) := (y = x + 1); then t >= x + 1 makes b true.
; Once answered unsat at once: reading P as a function f, the question whether
; some f satisfies the clause was handed to the solver with the let's variable
; lifted out of the universal block, as one Boolean fixed for every x and t,
; which cannot equal (f(x) > x /\ f(x) <= t) for all t.  Expected: sat.
(set-logic HORN)
(declare-fnp P (Int Int) Bool)
(assert (forall ((x Int) (y Int) (t Int)) (=> (P x y) (let ((b (and (> y x) (<= y t)))) (or (< t (+ x 1)) b (and b (or (>= x y) (> t y))))))))
(check-sat)
