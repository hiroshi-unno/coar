; The SMT-LIB2 fixpoint format with a universally quantified function and a ground law: the law allows f(0) = 5
; and Inv asks f(0) >= 6, so the query is invalid.  Its twin smt2_law_function_ground_nu_valid.smt2 asks
; f(0) >= 1.
(declare-forall-fun f (Int) Int :law (>= (f 0) 5))
(declare-fun Inv (Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (forall ((n Int)) (Inv n)))
(assert (and nu (forall ((n Int)) (= (Inv n) (and (>= (f 0) 6) (Inv (+ n 1)))))))
(check-sat)
