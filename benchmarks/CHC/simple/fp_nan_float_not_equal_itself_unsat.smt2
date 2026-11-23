; sv-benchmarks c/float-benchs/nan_float.c read bit-precisely: a nondeterministic
; float may be NaN, and NaN == NaN is false, so the violation is reachable.
; Reading the floats as reals (no NaN) answers it safe, wrongly.
(set-logic HORN)
(declare-fun X ((_ FloatingPoint 8 24)) Bool)
(assert (forall ((x Float32)) (X x)))
(assert (forall ((x Float32)) (=> (and (X x) (not (fp.eq x x))) false)))
(check-sat)
