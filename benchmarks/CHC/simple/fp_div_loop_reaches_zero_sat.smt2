; The safe twin of sv-benchmarks c/floats-esbmc-regression/Float_div_bad.c: with
; x = x / 2.5f, binary32 rounds the least positive subnormal divided by 2.5 to
; zero, so the loop exits only at x == 0 and the assertion holds.
; L = {(x, x1) | x is not NaN, 0 <= x <= 1, x1 = x / 2.5} is a solution.
(set-logic HORN)
(declare-fun L ((_ FloatingPoint 8 24) (_ FloatingPoint 8 24)) Bool)
(define-fun d ((v Float32)) Float32 (fp.div RNE v ((_ to_fp 8 24) RNE 2.5)))
(assert (forall ((x Float32) (x1 Float32))
  (=> (and (= x ((_ to_fp 8 24) RNE 1.0)) (= x1 (d x))) (L x x1))))
(assert (forall ((x Float32) (x1 Float32) (xn Float32) (x1n Float32))
  (=> (and (L x x1) (not (fp.eq x1 x)) (= xn x1) (= x1n (d xn))) (L xn x1n))))
(assert (forall ((x Float32) (x1 Float32))
  (=> (and (L x x1) (fp.eq x1 x) (not (fp.eq x (_ +zero 8 24)))) false)))
(check-sat)
