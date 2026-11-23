; A nullary unknown with a dependency set, written in term position (an operand of =): it denotes the
; unknown applied to its implicit dependency arguments.  Q(c) := c > 0 is a solution.  expected: sat
(set-logic DQHORN)
(declare-forall-fun c () Int)
(declare-dep-exists-fun Q (c) () Bool)
(assert (= Q (> c 0)))
(check-sat)
