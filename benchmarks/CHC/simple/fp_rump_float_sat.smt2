; sv-benchmarks c/float-benchs/Rump_float.c read bit-precisely: Rump's expression
; evaluated in binary32 is about 6.3e29, so the assertion r >= 0 holds; over the
; reals it is about -0.83 and reading the floats as reals reports a violation.
(set-logic HORN)
(declare-fun R ((_ FloatingPoint 8 24)) Bool)
(define-fun c ((v Real)) Float32 ((_ to_fp 8 24) RNE v))
(assert (forall ((x Float32) (y Float32) (r Float32))
  (=> (and (= x (c 77617.0)) (= y (c 33096.0))
           (= r (fp.add RNE
                  (fp.add RNE
                    (fp.add RNE
                      (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (c 333.75) y) y) y) y) y) y)
                      (fp.mul RNE (fp.mul RNE x x)
                        (fp.sub RNE
                          (fp.sub RNE
                            (fp.sub RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (c 11.0) x) x) y) y)
                                        (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE y y) y) y) y) y))
                            (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (c 121.0) y) y) y) y))
                          (c 2.0))))
                    (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (fp.mul RNE (c 5.5) y) y) y) y) y) y) y) y))
                  (fp.div RNE x (fp.mul RNE (c 2.0) y)))))
      (R r))))
(assert (forall ((r Float32)) (=> (and (R r) (not (fp.geq r (_ +zero 8 24)))) false)))
(check-sat)
