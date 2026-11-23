; Satisfiable.  A functional witness Sk(x, y) whose result reaches only the pure
; parts of its clauses once Inv := true is found:
;   Inv(x) /\ Sk(x, y) /\ y > x => Inv(y)
;   Inv(x) /\ Sk(x, y) /\ not (y > x) => false
; Preprocessing removes Sk and restores the quantifier (forall x. exists y. y > x).
; The printed model must still define Sk by a total, single-valued choice of a
; y > x; a placeholder Sk(x, y) := (y = 0) violates the second clause, and the
; solution check reports it.  Expected: sat, with the solution check passing.
(set-logic HORN)
(declare-fun Inv (Int) Bool)
(declare-fnp Sk (Int Int) Bool)
(assert (forall ((x Int)) (Inv x)))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (Sk x y) (> y x)) (Inv y))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (Sk x y) (not (> y x))) false)))
(check-sat)
