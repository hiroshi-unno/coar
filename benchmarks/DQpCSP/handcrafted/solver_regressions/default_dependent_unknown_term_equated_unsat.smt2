; A plain nullary declare-fun after a Boolean universal depends on it by default; in term position it
; is P applied to b.  P(b) = b and P(b) = (not b) cannot both hold.  expected: unsat
(set-logic DQHORN)
(declare-forall-fun b () Bool)
(declare-fun P () Bool)
(assert (= P b))
(assert (= P (not b)))
(check-sat)
