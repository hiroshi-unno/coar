; As nullary_dependent_unknown_term_equated_sat.smt2, equated with two formulas that disagree at c = 1:
; Q(1) = (1 > 0) and Q(1) = (1 > 1).  expected: unsat
(set-logic DQHORN)
(declare-forall-fun c () Int)
(declare-dep-exists-fun Q (c) () Bool)
(assert (= Q (> c 0)))
(assert (= Q (> c 1)))
(check-sat)
