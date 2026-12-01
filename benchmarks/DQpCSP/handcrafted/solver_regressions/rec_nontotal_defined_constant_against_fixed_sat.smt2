; The mirror of rec_nontotal_defined_constant_against_universal_unsat.smt2 with the universal
; replaced by a fixed value: h(x) = h(x) has every function as a solution, among them
; lambda x. 5, so h(0) = 5 is satisfiable.  Reading the definition as "every solution must
; satisfy the constraint" would answer unsat.
(set-logic DQHORN)
(define-fun-rec h ((x Int)) Int (h x))
(assert (= (h 0) 5))
(check-sat)
