(set-logic HORN)
(declare-fun |test[:0]@75| (Int) Bool)
(declare-fun |test[:1]@76| (Int Int) Bool)

(assert (forall ((A Int)) (|test[:0]@75| A)))
(assert (forall ((A Int) (B Int))
  (=> (|test[:0]@75| A) (|test[:1]@76| A B))))
(assert (forall ((A Int) (B Int))
  (let ((a!1 (not (= 0 (+ (- 1 B) A)))))
       (=> (and (|test[:1]@76| A B) a!1) false))))

(check-sat)
(exit)
