; The SMT-LIB2 fixpoint format with a recursive function: sum(3) = 6, so P(3) asking sum(n) = 7 is invalid.  Its
; twin smt2_recursive_sum_nu_valid.smt2 asks sum(n) = 6.
(define-fun-rec sum ((n Int)) Int (ite (<= n 0) 0 (+ n (sum (- n 1)))))
(declare-fun P (Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (P 3))
(assert (and nu (forall ((n Int)) (= (P n) (and (= (sum n) 7) (P n))))))
(check-sat)
