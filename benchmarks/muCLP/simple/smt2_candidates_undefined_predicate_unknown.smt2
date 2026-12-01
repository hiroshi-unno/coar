; The SMT-LIB2 fixpoint format with a candidate declaration for a predicate the file does not define (Q): the
; reader refuses the file in one line naming Q rather than dropping the declaration.  Otherwise the same problem
; as smt2_candidates_counter_invariant_nu_valid.smt2.
(declare-fun Inv (Int Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
(assert (and nu (forall ((x Int) (y Int)) (= (Inv x y) (and (>= y 0) (Inv (+ x 1) (+ y x)))))))
(set-info :candidates (Q ((a Int) (b Int)) ((>= a 0))))
(check-sat)
