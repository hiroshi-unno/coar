; expected: unsat (by hand)
;
; Two goal clauses over the same two witnesses F1, F2, applied to the same arguments.  Each
; clause alone is satisfied by some choice of the witnesses: the first by s2 := s1, the second
; by (s1, s2) := (x, r).  Together they ask for a pair (s1, s2) in R with s2 /= s1 + 1 whenever
; R(x, r) and r < x + 2, which the one-point R = {(0, 1)} refutes at x = 0, r = 1: the only pair
; in R is (0, 1), and 1 = 0 + 1.
;
; So only the conjunction of the two clauses, read as one consequence of the witnesses'
; totality (forall R x r. exists s1 s2. both conclusions), is refuted; a rule that reads one
; clause at a time finds each clause satisfiable by totality.  This is the shape that remains of
; a universally quantified body premise once every other unknown is eliminated.
(set-logic DQHORN)
(declare-forall-fun R (Int Int) Bool)
(declare-fnp F1 ((Array Int (Array Int Bool)) Int Int Int) Bool)
(declare-fnp F2 ((Array Int (Array Int Bool)) Int Int Int) Bool)
(assert (forall ((x Int) (r Int) (s1 Int) (s2 Int))
  (=> (and (F1 R x r s1) (F2 R x r s2) (R x r) (< r (+ x 2)))
      (not (= s2 (+ s1 1))))))
(assert (forall ((x Int) (r Int) (s1 Int) (s2 Int))
  (=> (and (F1 R x r s1) (F2 R x r s2) (R x r) (< r (+ x 2)))
      (R s1 s2))))
(check-sat)
(exit)
