; Termination as a universally quantified CHC with bounded nondeterminism.
;
; Program:  l0: x := 10;  l1: while (x > 0) { x := x - 1  []  skip };  exit
; The demonic choice can always take skip, so the run from l0 can diverge.  T_l, the set of
; configurations from which every run terminates, has the least solution T1 = {x <= 0}, so T0 is
; not derived and the system is SATISFIABLE (T1 := x <= 0, T0 := false).
;
; The universal premise ranges over the successors x - 1 and x, each a function of x: the bounded
; fragment, in which unfolding the premise into its two instances gives plain Horn clauses with the
; same solutions (Faella and Parlato, AAAI 2023).  expected: sat
(set-logic HORN)
(declare-fun T0 () Bool)
(declare-fun T1 (Int) Bool)
(assert (forall ((x Int))
  (=> (and (forall ((y Int)) (=> (and (> x 0) (or (= y (- x 1)) (= y x))) (T1 y))))
      (T1 x))))
(assert (=> (T1 10) T0))
(assert (=> T0 false))
(check-sat)
