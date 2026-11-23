; An existential chosen before the probabilistic variable, with a universal after it: the prefix the exact
; solver cannot take.  The probability is 1/2: forall z in [0,1] forces x = 0 (when y >= 1/2) or x = 1 (when
; y < 1/2), either choice wins with probability 1/2, and any other x with probability 0.  The threshold 1/10
; is far below 1/2, so the answer is sat; the sampling solver answered unsat here, because its per-sample
; check let the inner player move x within 0 <= x <= 1 instead of fixing it.  The expected output is unknown.
(set-info :threshold 0.1)
(assert
    (exists ((x Real))
        (random ((y (Uniform 0 1)))
            (forall ((z Real))
                (and
                    (and (<= 0 x) (<= x 1))
                    (=>
                        (and (<= 0 z) (<= z 1))
                        (or
                            (and (>= y 0.5) (>= z x))
                            (and (< y 0.5) (<= z x)))))))))
