; Satisfiable.  The real-valued twin of fn_witness_restored_int_model_checks_sat:
;   Inv(x) /\ Sk(x, y) /\ y > x => Inv(y)
;   Inv(x) /\ Sk(x, y) /\ not (y > x) => false
; over Real.  Preprocessing removes Sk and restores the quantifier; the reals have
; no well-founded order a formula can choose by, so no definition of Sk is
; printed (the answer says only that a witness exists) and the solution check
; must report Sk unchecked, never a placeholder that fails.  Expected: sat.
(set-logic HORN)
(declare-fun Inv (Real) Bool)
(declare-fnp Sk (Real Real) Bool)
(assert (forall ((x Real)) (Inv x)))
(assert (forall ((x Real) (y Real)) (=> (and (Inv x) (Sk x y) (> y x)) (Inv y))))
(assert (forall ((x Real) (y Real)) (=> (and (Inv x) (Sk x y) (not (> y x))) false)))
(check-sat)
