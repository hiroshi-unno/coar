; an integer universal: c * x >= 1 for every integer x >= 1 holds for every c >= 1
(declare-const c Real)
(assert (forall ((x Int)) (=> (>= x 1) (>= (* c x) 1))))
(check-sat)
(get-model)
