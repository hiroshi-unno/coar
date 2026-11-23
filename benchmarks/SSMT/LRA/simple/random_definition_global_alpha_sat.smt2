; Alpha-renaming only the draw must preserve the capture fixture's meaning.
(declare-const x Real)
(define-fun g () Real x)
(assert (= x 5.0))
(assert (random ((y (Uniform 0.0 1.0))) (> g 4.0)))
