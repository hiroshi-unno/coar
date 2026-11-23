; a^2 = 2 with a >= 0, stated as two entailments over an unused universal t >= 0 and a plain constraint:
; the only solution is a = sqrt 2, which no rational satisfies, so the model is an algebraic number.
(declare-const a Real)
(assert (>= a 0))
(assert (forall ((t Real)) (=> (>= t 0) (>= (- (* a a) 2) 0))))
(assert (forall ((t Real)) (=> (>= t 0) (>= (- 2 (* a a)) 0))))
(check-sat)
(get-model)
