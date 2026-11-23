; The unsat twin of angelic_choice_some_run_terminates_sat.smt2: the same program with the non-deterministic
; choice restricted to y <= 0,
;
;   let rec down x = if x <= 0 then () else let y = * (with y <= 0) in down (x - y)
;
; and the same claim  down : (x :forall int) -> {u : unit | true}^{exists exists}  (some evaluation
; terminates).  It is false: from any x > 0 every choice gives x - y >= x > 0, so no evaluation reaches the
; base case.  Hand-written, from the refinement type system of Unno, Satake and Terauchi, "Relatively Complete
; Refinement Type System for Verification of Higher-Order Non-deterministic Programs", POPL 2018, with every
; refinement an unknown.  The choice's type is {y | y <= 0}, so T-Skolem's predicate must select a value of
; that type: the non-emptiness premise  Inv(x) /\ x > 0 => exists y. y <= 0 /\ Sk(x, y)  becomes Sk functional
; plus the clause  Inv(x) /\ x > 0 /\ Sk(x, y) => y <= 0.
; Expected: unsat.  Proof: Inv holds everywhere by the entry clause.  Sk is total, so for x0 = 1 there is y0
; with Sk(1, y0), and y0 <= 0; then R(1, x1) for x1 = 1 - y0 >= 1 > 0, and the same step from x1 gives
; R(x1, x2) with x2 >= x1 > 0, and so on: an infinite R-chain, so R is not well-founded.
(set-logic HORN)
(declare-fun Inv (Int) Bool)
(declare-fnp Sk (Int Int) Bool)
(declare-wfp R (Int Int) Bool)
; entry: down is called with any integer (its argument is bound universally)
(assert (forall ((x Int)) (Inv x)))
; the chosen value has the choice's type y <= 0
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (> x 0) (Sk x y)) (<= y 0))))
; the recursive call  down (x - y)  under the guard x > 0: it lies in the invariant ...
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (> x 0) (Sk x y)) (Inv (- x y)))))
; ... and in the well-founded relation (T-Total)
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (> x 0) (Sk x y)) (R x (- x y)))))
(check-sat)
