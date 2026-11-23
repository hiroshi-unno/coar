; Cinderella-Stepmother, U = 2 - eps for every eps > 0, from the paper's Section 5 / Table 1 (non-linear variant):
; Chatterjee, Kafshdar Goharshady, Karrabi, Seeliger, Zikelic, "Automated Approach for Solving Infinite-state
; Polynomial Reachability Games", IJCAI 2026, pp. 45-53, https://doi.org/10.24963/ijcai.2026/6.
; OUR encoding of the paper's prose (it ships no files).  Five real buckets b1..b5 on a circle, all empty;
; Stepmother (REACH) moves first: b_i' >= b_i and sum (b_i' - b_i)^2 <= 1 (non-linear pour; read as replacing the sum = 1 of the classical pour);
; Cinderella (SAFE) then empties two neighbouring buckets.  REACH wins once a bucket exceeds U after a pour.
; SM(b): Stepmother to move; C(b): Cinderella to move; both least fixpoints (the attractor).
; Non-linear: the sum of squares in the pour.
; Expected: Stepmother wins for every capacity below 2 (paper, Section 5; Bodlaender et al. for the classical
; game; every classical pour is a pour here, so her classical strategy still wins).
; As a universally quantified CHC: SM(b) <- pour(b, b') and (overflow(b') or C(b')); C(b) <- (forall b'.
; cinderella(b, b') -> SM(b')); the least solution is the attractor, and the goal SM(0) -> false is
; unsat iff Stepmother wins for every eps > 0.
; expected: unsat
(set-logic HORN)
(declare-fun SM (Real Real Real Real Real Real) Bool)
(declare-fun C (Real Real Real Real Real Real) Bool)
(assert (forall ((b1 Real) (b2 Real) (b3 Real) (b4 Real) (b5 Real) (eps Real) (b1p Real) (b2p Real) (b3p Real) (b4p Real) (b5p Real)) (=> (and (and (>= b1p b1) (>= b2p b2) (>= b3p b3) (>= b4p b4) (>= b5p b5) (<= (+ (* (- b1p b1) (- b1p b1)) (* (- b2p b2) (- b2p b2)) (* (- b3p b3) (- b3p b3)) (* (- b4p b4) (- b4p b4)) (* (- b5p b5) (- b5p b5))) 1.0)) (or (> b1p (- 2.0 eps)) (> b2p (- 2.0 eps)) (> b3p (- 2.0 eps)) (> b4p (- 2.0 eps)) (> b5p (- 2.0 eps)))) (SM b1 b2 b3 b4 b5 eps))))
(assert (forall ((b1 Real) (b2 Real) (b3 Real) (b4 Real) (b5 Real) (eps Real) (b1p Real) (b2p Real) (b3p Real) (b4p Real) (b5p Real)) (=> (and (and (>= b1p b1) (>= b2p b2) (>= b3p b3) (>= b4p b4) (>= b5p b5) (<= (+ (* (- b1p b1) (- b1p b1)) (* (- b2p b2) (- b2p b2)) (* (- b3p b3) (- b3p b3)) (* (- b4p b4) (- b4p b4)) (* (- b5p b5) (- b5p b5))) 1.0)) (C b1p b2p b3p b4p b5p eps)) (SM b1 b2 b3 b4 b5 eps))))
(assert (forall ((b1 Real) (b2 Real) (b3 Real) (b4 Real) (b5 Real) (eps Real)) (=> (forall ((b1p Real) (b2p Real) (b3p Real) (b4p Real) (b5p Real)) (=> (or (and (= b1p 0.0) (= b2p 0.0) (= b3p b3) (= b4p b4) (= b5p b5)) (and (= b1p b1) (= b2p 0.0) (= b3p 0.0) (= b4p b4) (= b5p b5)) (and (= b1p b1) (= b2p b2) (= b3p 0.0) (= b4p 0.0) (= b5p b5)) (and (= b1p b1) (= b2p b2) (= b3p b3) (= b4p 0.0) (= b5p 0.0)) (and (= b1p 0.0) (= b2p b2) (= b3p b3) (= b4p b4) (= b5p 0.0))) (SM b1p b2p b3p b4p b5p eps))) (C b1 b2 b3 b4 b5 eps))))
(assert (forall ((eps Real)) (=> (and (> eps 0.0) (SM 0.0 0.0 0.0 0.0 0.0 eps)) false)))
(check-sat)
