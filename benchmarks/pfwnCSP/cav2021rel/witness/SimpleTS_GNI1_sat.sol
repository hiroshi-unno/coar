(define-fun Inv ((x0 Int) (x1 Int) (x2 Int) (x3 Int) (x4 Bool) (x5 Int) (x6 Int) (x7 Bool) (x8 Int) (x9 Int)) Bool
  (and (= x2 0) (>= x3 0) (or x7 (= (+ x8 x9) (+ x0 x1)))))
(define-fun WF_R2 ((x0 Int) (x1 Int) (x2 Int) (x3 Int) (x4 Int) (x5 Int) (x6 Int) (x7 Int)) Bool
  (and (= x4 x0) (= x5 x1) (= x7 x3)
       (or (and (< x2 (- (+ x0 x1) x3)) (= x6 (+ x2 1))) (and (> x2 (- (+ x0 x1) x3)) (= x6 (- x2 1))))))
(define-fun FN_DB ((x0 Int) (x1 Int) (x2 Int) (x3 Int) (x4 Int)) Bool (= x4 0))
(define-fun FN_R_sel ((x0 Int) (x1 Int) (x2 Int) (x3 Int) (x4 Int)) Bool (= x4 (- (- (+ x0 x1) x3) x2)))
