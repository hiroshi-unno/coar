; A Gaussian draw in the innermost position: P(x <= 0) for x ~ N(0, 1) is 1/2, above the threshold 3/10, so
; the answer is sat.  The exact solver measures uniform supports only, so the expected output is unknown (it
; was an uncaught exception).
(set-info :threshold 0.3)
(assert
    (random ((x (Gauss 0 1)))
        (<= x 0)))
