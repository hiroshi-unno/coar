; g closes over global x=5; the random x is a different lexical variable.
(declare-const x Real)
(define-fun g () Real x)
(assert (= x 5.0))
(assert (random ((x (Uniform 0.0 1.0))) (> g 4.0)))
