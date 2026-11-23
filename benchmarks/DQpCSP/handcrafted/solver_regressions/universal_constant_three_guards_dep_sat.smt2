; The open-constant example with c universal and P depending on c (its
; dependency set {c}).  P(x) := (x = 0 /\ c != 2) \/ (x = 1 /\ c = 1) is a
; solution.  After the reduction c is an argument of P, and identifying
; P(c1, 0) with P(c2, 0) asserts c1 = c2: three identifications and guards
; that hold pairwise but not jointly.  The fourth clause is vacuous for the
; solution (P is false at x >= 10) and only keeps P recursive, so that
; preprocessing cannot eliminate it and the CEGIS loop runs.  Expected: sat.
(set-logic DQHORN)
(declare-forall-fun c () Int)
(declare-dep-exists-fun P (c) (Int) Bool)
(assert (=> (or (= c 0) (= c 1)) (P 0)))
(assert (=> (and (or (= c 1) (= c 2)) (P 0)) (P 1)))
(assert (=> (and (or (= c 0) (= c 2)) (P 1)) false))
(assert (forall ((x Int)) (=> (and (>= x 10) (P x)) (P (+ x 1)))))
(check-sat)
