; The mirror of rec_nontotal_defined_through_dependent_unknown_universal_unsat.smt2 with the
; universal replaced by a fixed value: h := lambda x. 5 solves h(x) = h(x), and p := lambda x. x = 5
; then meets both clauses, so the problem is satisfiable.
(set-logic DQHORN)
(define-fun-rec h ((x Int)) Int (h x))
(declare-fun p (Int) Bool)
(assert (forall ((x Int)) (=> (= x (h 0)) (p x))))
(assert (forall ((x Int)) (=> (p x) (= x 5))))
(check-sat)
