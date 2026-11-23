(define-fun Inv ((x0 Int) (x1 Int) (x2 Int) (x3 Bool) (x4 Int) (x5 Int) (x6 Bool) (x7 Int) (x8 Int)) Bool
  (and (= x1 0) (>= x2 0) (= x5 x8) (>= x7 x8) (or (< x0 x8) (<= x7 x0)) (or x6 (>= x7 x0)) (or x3 (>= x4 x5))))
(define-fun FN_R_sel ((x0 Int) (x1 Int) (x2 Int) (x3 Int)) Bool (= x3 (ite (< x1 x0) 0 1)))
(define-fun WF_R2 ((x0 Int) (x1 Int) (x2 Int) (x3 Int) (x4 Int) (x5 Int)) Bool
  (and (< x1 x0) (> x4 x1) (<= x4 x0) (= x3 x0)))
(define-fun FN_DB ((x0 Int) (x1 Int) (x2 Int) (x3 Int) (x4 Int)) Bool (= x4 0))
