; an unknown of sort Int that would have to be 1/2: no integer solution
; (n = 1/2 is a solution over the reals), so the answer must not be sat
(declare-const n Int)
(assert (forall ((x Real)) (=> (>= x 0) (= (* 2 n x) x))))
(check-sat)
(get-model)
