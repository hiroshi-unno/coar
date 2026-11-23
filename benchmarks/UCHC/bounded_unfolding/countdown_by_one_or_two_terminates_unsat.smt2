; Termination as a universally quantified CHC with bounded nondeterminism.
;
; Program:  l0: x := 10;  l1: while (x > 0) { x := x - 1  []  x := x - 2 };  exit
; T_l is the set of configurations from which every run terminates.  Every run terminates, so the
; least solution holds T1 everywhere and T0 is derived: the goal "the initial configuration
; diverges" fails, and the system is UNSATISFIABLE.
;
; The universal premise of the l1 clause ranges over the two successors x - 1 and x - 2, each a
; function of x: the bounded fragment, in which unfolding the premise into its two instances gives
; plain Horn clauses with the same solutions (Faella and Parlato, AAAI 2023).  expected: unsat
(set-logic HORN)
(declare-fun T0 () Bool)
(declare-fun T1 (Int) Bool)
(assert (forall ((x Int))
  (=> (and (forall ((y Int)) (=> (and (> x 0) (or (= y (- x 1)) (= y (- x 2)))) (T1 y))))
      (T1 x))))
(assert (=> (T1 10) T0))
(assert (=> T0 false))
(check-sat)
