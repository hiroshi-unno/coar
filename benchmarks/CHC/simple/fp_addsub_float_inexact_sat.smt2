; sv-benchmarks c/float-benchs/addsub_float_inexact.c read bit-precisely: in
; binary32, 1e8 + 1 and 1e8 - 1 both round to 1e8, so r = y - z is zero and the
; assertion r == 0 holds.  R = {r | r is a zero} is a solution.  Reading the
; floats as reals gives r = 2 and a wrong violation.
(set-logic HORN)
(declare-fun R ((_ FloatingPoint 8 24)) Bool)
(assert (forall ((x Float32) (y Float32) (z Float32) (r Float32))
  (=> (and (= x ((_ to_fp 8 24) RNE 100000000.0))
           (= y (fp.add RNE x ((_ to_fp 8 24) RNE 1.0)))
           (= z (fp.sub RNE x ((_ to_fp 8 24) RNE 1.0)))
           (= r (fp.sub RNE y z)))
      (R r))))
(assert (forall ((r Float32)) (=> (and (R r) (not (fp.eq r (_ +zero 8 24)))) false)))
(check-sat)
