; The SMT-LIB2 fixpoint format (mu/nu marker constants, read by -p muclp) with declared candidates.  Inv x y holds
; when y >= 0 along the whole run (x, y) -> (x + 1, y + x) from (x, y), a greatest fixpoint; from (0, 0) both stay
; non-negative, so the query is valid.  The invariant needed for it is x >= 0 /\ y >= 0, which is not inductive
; without x >= 0.  The (set-info :candidates ...) line declares three atoms for Inv under names of its own (a, b),
; read at Inv's parameters by position: the two conjuncts of that invariant and b = 0, which is not inductive and is
; offered only to show that a declared atom is a hint, never an assertion.
(declare-fun Inv (Int Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (Inv x y))))
(assert (and nu (forall ((x Int) (y Int)) (= (Inv x y) (and (>= y 0) (Inv (+ x 1) (+ y x)))))))
(set-info :candidates (Inv ((a Int) (b Int)) ((>= a 0) (>= b 0) (= b 0))))
(check-sat)
