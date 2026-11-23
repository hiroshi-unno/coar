(set-logic HORN)
(declare-fun |test[:0]@215| (Int) Bool)
(declare-fun |test[:1]@216| (Int Bool) Bool)

(assert (forall ((A Int)) (|test[:0]@215| A)))
(assert (forall ((A Bool) (B Int) (C Int))
  (let ((a!1 (and (|test[:0]@215| C) (|test[:0]@215| B) (= A (= (- C B) 0)))))
       (=> a!1 (|test[:1]@216| B A)))))
(assert (forall ((A Int) (B Bool))
  (=> (and (|test[:1]@216| A B) (not (= B false))) false)))

(check-sat)
(exit)
