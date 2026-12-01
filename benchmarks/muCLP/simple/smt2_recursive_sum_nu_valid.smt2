; The SMT-LIB2 fixpoint format with a recursive function: sum(n) = n + (n-1) + ... + 1.  P(n) asks sum(n) = 6 and
; steps to itself; asked at n = 3 it is valid.  Its twin smt2_recursive_sum_nu_invalid.smt2 asks sum(n) = 7.
(define-fun-rec sum ((n Int)) Int (ite (<= n 0) 0 (+ n (sum (- n 1)))))
(declare-fun P (Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (P 3))
(assert (and nu (forall ((n Int)) (= (P n) (and (= (sum n) 6) (P n))))))
(check-sat)
