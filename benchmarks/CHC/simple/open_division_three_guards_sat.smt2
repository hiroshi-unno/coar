; The open-constant example with the constant written as an open term,
; (div 1 0), whose value the theory leaves to the model.  Satisfiable under
; the per-model reading: in each model, with o the value of (div 1 0),
; P(x) := (x = 0 /\ o != 2) \/ (x = 1 /\ o = 1) satisfies the three clauses.
; Every pair of the guards o in {0,1}, o in {1,2}, o in {0,2} holds in some
; model and the three hold in none, so a refutation checking guards pair by
; pair would answer unsat.  No solution avoiding the open term exists, so a
; solver deciding the stronger exists-sigma.forall-M question may answer
; unknown; unsat is wrong.  Expected: sat.
(set-logic HORN)
(declare-fun P (Int) Bool)
(assert (=> (or (= (div 1 0) 0) (= (div 1 0) 1)) (P 0)))
(assert (=> (and (or (= (div 1 0) 1) (= (div 1 0) 2)) (P 0)) (P 1)))
(assert (=> (and (or (= (div 1 0) 0) (= (div 1 0) 2)) (P 1)) false))
(check-sat)
