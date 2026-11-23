; The SMT-LIB2 fixpoint format (mu/nu marker constants, read by -p muclp): P x = P (x + 1) under the greatest
; fixpoint is true everywhere, so the query is valid.  The marker stands after the definition here, and G is an
; unmarked non-recursive definition.  Its twin smt2_marker_successor_loop_mu_invalid.smt2 differs only in the marker.
(declare-fun G (Int) Bool)
(declare-fun P (Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (forall ((x Int)) (G x)))
(assert (forall ((x Int)) (= (G x) (P x))))
(assert (and (forall ((x Int)) (= (P x) (P (+ x 1)))) nu))
(check-sat)
