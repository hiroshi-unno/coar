; A point draw whose event holds surely has probability exactly 1, which never exceeds the threshold 1.
; The expected output is unsat.
(set-info :threshold 1)
(assert (random ((y (Uniform 1.0 1.0))) (>= y 1.0)))
