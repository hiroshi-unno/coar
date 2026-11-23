; The faulty mixing robot of the paper's Section 5, defined in Appendix F of its extended version
; (arXiv:2605.10169v1):
; Chatterjee, Kafshdar Goharshady, Karrabi, Seeliger, Zikelic, "Automated Approach for Solving Infinite-state
; Polynomial Reachability Games", IJCAI 2026, pp. 45-53, https://doi.org/10.24963/ijcai.2026/6.
; OUR encoding (the paper ships no files).  (a, b) >= 0 from (0, 0); the robot (REACH) adds da, db >= 0 with
; da + db <= 1; the fault (SAFE) adds ea, eb in [0, 0.2]; REACH wins once a > 9b and a + b > 10 after its move.
; Turns as the main text reads ("an adversary that can increase each of a and b by 0.2 in every other
; step"): Robot1 -> Robot2 -> Fault -> Robot1, the target checked after either robot move.
; Non-linear: nothing (linear real arithmetic).
; Expected: REACH wins, by hand: adding 1 to a at every move gives a >= m and b <= 0.1(m - 1) after the
; m-th robot move, so a > 9b always holds and a + b > 10 from m = 11 on.
; As a universally quantified CHC: the robot's move existential (its successor as fresh variables), the
; fault's universal in the premise; the least solution is the attractor, and the goal is unsat iff REACH wins.
; expected: unsat
(set-logic HORN)
(declare-fun R1 (Real Real) Bool)
(declare-fun R2 (Real Real) Bool)
(declare-fun F (Real Real) Bool)
(assert (forall ((a Real) (b Real) (ap Real) (bp Real)) (=> (and (and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0)) (and (> ap (* 9.0 bp)) (> (+ ap bp) 10.0))) (R1 a b))))
(assert (forall ((a Real) (b Real) (ap Real) (bp Real)) (=> (and (and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0)) (R2 ap bp)) (R1 a b))))
(assert (forall ((a Real) (b Real) (ap Real) (bp Real)) (=> (and (and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0)) (and (> ap (* 9.0 bp)) (> (+ ap bp) 10.0))) (R2 a b))))
(assert (forall ((a Real) (b Real) (ap Real) (bp Real)) (=> (and (and (>= ap a) (>= bp b) (<= (+ (- ap a) (- bp b)) 1.0)) (F ap bp)) (R2 a b))))
(assert (forall ((a Real) (b Real)) (=> (forall ((ap Real) (bp Real)) (=> (and (<= a ap) (<= ap (+ a 0.2)) (<= b bp) (<= bp (+ b 0.2))) (R1 ap bp))) (F a b))))
(assert (=> (R1 0.0 0.0) false))
(check-sat)
