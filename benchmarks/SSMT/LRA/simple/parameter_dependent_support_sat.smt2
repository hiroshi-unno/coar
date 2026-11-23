; C388: a=2,b=3 gives probability3/5, so this formula is Sat.
; Current exact solver safely declines parameter-dependent real support.
(assert (exists ((a Real) (b Real)) (random ((y (Uniform 0.0 (+ a b)))) (and (>= a 2.0) (>= b 1.0) (<= y b)))))
