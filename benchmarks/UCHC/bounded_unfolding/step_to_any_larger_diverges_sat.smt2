; Termination as a universally quantified CHC with unbounded nondeterminism.
;
; Program:  l0: x := 0;  l1: while (true) { x := any value larger than x }
; No run terminates, so T1 (the configurations from which every run terminates) is empty in the
; least solution, T0 is not derived, and the system is SATISFIABLE (T1 := false, T0 := false).
;
; The universal premise ranges over every y > x, infinitely many successors that no equation
; defines: outside the bounded fragment of Faella and Parlato (AAAI 2023), so a reduction to plain
; Horn clauses by unfolding the premise does not apply and must decline.  expected: sat
(set-logic HORN)
(declare-fun T0 () Bool)
(declare-fun T1 (Int) Bool)
(assert (forall ((x Int))
  (=> (forall ((y Int)) (=> (> y x) (T1 y)))
      (T1 x))))
(assert (=> (T1 0) T0))
(assert (=> T0 false))
(check-sat)
