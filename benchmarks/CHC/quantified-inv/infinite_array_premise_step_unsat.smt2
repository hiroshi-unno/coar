; The premise of the first clause holds only of arrays that grow without bound
; (a[j] > j at every j >= 0); it is satisfiable, by a = lambda j. j + 1, so the
; system has no solution: P(10000, a) is forced and the third clause forbids it.
; A countermodel of the first clause under any candidate that excludes x = 10000
; needs such an array, which is neither constant nor finitely many stored entries.
; The second clause keeps P recursive.
(set-logic HORN)
(declare-fun P (Int (Array Int Int)) Bool)
(assert (forall ((x Int) (a (Array Int Int)))
  (=> (and (forall ((j Int)) (or (< j 0) (> (select a j) j))) (>= x 10000)) (P x a))))
(assert (forall ((x Int) (a (Array Int Int)))
  (=> (P x a) (P (+ x 1) a))))
(assert (forall ((x Int) (a (Array Int Int)))
  (=> (and (P x a) (>= x 0)) false)))
(check-sat)
