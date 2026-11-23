; n^2 + a n + b >= 0 for every real n, with a >= 2: holds for b >= a^2 / 4 (e.g. a = 2, b = 1).
; No premise bounds n, so no product of premises certifies it; a sum of squares does.
(declare-const a Real)
(declare-const b Real)
(assert (>= a 2))
(assert (forall ((n Real)) (>= (+ (* n n) (* a n) b) 0)))
(check-sat)
(get-model)
