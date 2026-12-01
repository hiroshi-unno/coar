; The SMT-LIB2 fixpoint format with a universally quantified function and a ground law: for every f with
; f(0) >= 5, f(0) >= 1 holds at every step of counting up, so the query is valid.  The law is a premise of the
; query and of Inv's body.  Its twin smt2_law_function_ground_nu_invalid.smt2 asks f(0) >= 6.
(declare-forall-fun f (Int) Int :law (>= (f 0) 5))
(declare-fun Inv (Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (forall ((n Int)) (Inv n)))
(assert (and nu (forall ((n Int)) (= (Inv n) (and (>= (f 0) 1) (Inv (+ n 1)))))))
(check-sat)
