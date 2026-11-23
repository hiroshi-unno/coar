; Direct x occurrence belongs to the random binder: Uniform[0,1] never exceeds4.
(declare-const x Real)
(define-fun g () Real x)
(assert (= x 5.0))
(assert (random ((x (Uniform 0.0 1.0))) (> x 4.0)))
