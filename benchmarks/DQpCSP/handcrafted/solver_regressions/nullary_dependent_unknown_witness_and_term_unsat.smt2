; As nullary_dependent_unknown_witness_and_term_sat.smt2, with a term occurrence that the only
; possible choice Q(c) = true violates at c = 0: the first assertion makes Q true at every c, the
; second makes Q(0) = (0 > 0).  A substitution that left the term occurrence in place could
; answer sat.  expected: unsat
(set-logic DQHORN)
(declare-forall-fun c () Int)
(declare-dep-exists-fun Q (c) () Bool)
(assert (exists ((y Int)) (and Q (= y c))))
(assert (= Q (> c 0)))
(check-sat)
