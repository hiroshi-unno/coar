; sv-benchmarks c/float-benchs/inv_square-1.c read bit-precisely: for a nonzero x
; in [-1, 1] the binary32 product x * x can underflow to zero (x = 1e-30), so the
; assertion y != 0 fails.  Reading the floats as reals answers it safe, wrongly.
(set-logic HORN)
(declare-fun S ((_ FloatingPoint 8 24) (_ FloatingPoint 8 24)) Bool)
(assert (forall ((x Float32) (y Float32))
  (=> (and (fp.geq x ((_ to_fp 8 24) RNE (- 1.0))) (fp.leq x ((_ to_fp 8 24) RNE 1.0))
           (not (fp.eq x (_ +zero 8 24))) (= y (fp.mul RNE x x)))
      (S x y))))
(assert (forall ((x Float32) (y Float32)) (=> (and (S x y) (fp.eq y (_ +zero 8 24))) false)))
(check-sat)
