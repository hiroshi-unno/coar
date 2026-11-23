; sv-benchmarks c/floats-esbmc-regression/Float_div_bad.c read bit-precisely:
; repeating x = x / 1.6f, binary32 stops moving at the least positive subnormal
; after 219 iterations, the loop exits with x != 0, and the assertion x == 0
; fails.  Over the reals the loop never ends, and reading the floats as reals
; answers it safe, wrongly.
(set-logic HORN)
(declare-fun L ((_ FloatingPoint 8 24) (_ FloatingPoint 8 24)) Bool)
(define-fun d ((v Float32)) Float32 (fp.div RNE v ((_ to_fp 8 24) RNE 1.6)))
(assert (forall ((x Float32) (x1 Float32))
  (=> (and (= x ((_ to_fp 8 24) RNE 1.0)) (= x1 (d x))) (L x x1))))
(assert (forall ((x Float32) (x1 Float32) (xn Float32) (x1n Float32))
  (=> (and (L x x1) (not (fp.eq x1 x)) (= xn x1) (= x1n (d xn))) (L xn x1n))))
(assert (forall ((x Float32) (x1 Float32))
  (=> (and (L x x1) (fp.eq x1 x) (not (fp.eq x (_ +zero 8 24)))) false)))
(check-sat)
