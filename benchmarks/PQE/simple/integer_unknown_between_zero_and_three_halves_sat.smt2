; an unknown of sort Int: 0 < n < 3/2 leaves only n = 1 among the integers
; (any n in the open interval among the reals), and n * x >= 0 for x >= 0
(declare-const n Int)
(assert (> n 0))
(assert (< (* 2 n) 3))
(assert (forall ((x Real)) (=> (>= x 0) (>= (* n x) 0))))
(check-sat)
(get-model)
