; The unknown occurs beneath an existential (the probes that define such an unknown -- true
; precondition, least and upper-bound definition -- select it) and in term position; every
; substitution of a definition must replace the term occurrence too.  Q(c) := true is a solution.
; expected: sat
(set-logic DQHORN)
(declare-forall-fun c () Int)
(declare-dep-exists-fun Q (c) () Bool)
(assert (exists ((y Int)) (and Q (= y c))))
(assert (= Q (>= c c)))
(check-sat)
