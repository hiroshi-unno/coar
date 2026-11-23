; A well-founded relation has no infinite chain, so a reflexive one does not
; exist: the constraint R(x, x) for every x is unsatisfiable.  The candidate
; R := true satisfies the clause, so only a kind-correct hypothesis space (or a
; kind check) keeps it from being printed as a solution.  Expected: unsat.
(set-logic HORN)
(declare-wfp R (Int Int) Bool)
(assert (forall ((x Int)) (R x x)))
(check-sat)
