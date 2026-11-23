; The faulty mixing robot of the paper's Section 5, defined in Appendix F of its extended version
; (arXiv:2605.10169v1):
; Chatterjee, Kafshdar Goharshady, Karrabi, Seeliger, Zikelic, "Automated Approach for Solving Infinite-state
; Polynomial Reachability Games", IJCAI 2026, pp. 45-53, https://doi.org/10.24963/ijcai.2026/6.
; OUR encoding (the paper ships no files).  (a, b) >= 0 from (0, 0); the robot (REACH) adds da, db >= 0 with
; da + db <= 1; the fault (SAFE) adds ea, eb in [0, 0.2]; REACH wins once a > 9b and a + b > 10 after its move.
; Turns as Appendix F defines them: Robot -> Fault -> Robot (R(a,b): robot to move, F(a,b): fault).
; Non-linear: nothing (linear real arithmetic).
; Expected: SAFE wins, by hand: the fault adds 0.2 to b at each of its turns, so after the robot's k-th
; move a <= k and b = 0.2(k - 1); a > 9b needs k < 2.25, and then a + b <= 2.2.  This contradicts the
; paper's report that its method solves the game (a REACH strategy found); see the other reading.
; As a universally quantified CHC: the robot's move existential (its successor as fresh variables), the
; fault's universal in the premise; the least solution is the attractor, and the goal is unsat iff REACH wins.
; expected: sat
(set-logic HORN)
(declare-fun R (Real Real) Bool)
(declare-fun F (Real Real) Bool)
(assert (forall ((a Real) (b Real) (ap Real) (bp Real)) (=> (and (and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0)) (and (> ap (* 9.0 bp)) (> (+ ap bp) 10.0))) (R a b))))
(assert (forall ((a Real) (b Real) (ap Real) (bp Real)) (=> (and (and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0)) (F ap bp)) (R a b))))
(assert (forall ((a Real) (b Real)) (=> (forall ((ap Real) (bp Real)) (=> (and (<= a ap) (<= ap (+ a 0.2)) (<= b bp) (<= bp (+ b 0.2))) (R ap bp))) (F a b))))
(assert (=> (R 0.0 0.0) false))
(check-sat)
