; Two counters over a sequence, each computed by a recursive predicate that steps an index j from 0 to n,
; and a goal whose pure part is a conjunction: rg87 holds (s, n, b, n, cnt(s, n, b), cnt(s, n, b - 1)) with
; cnt counting the first n elements below its bound, rg84 holds (s, n, b, n, occ(b - 1, s, n)).
; Unsatisfiable: at n = 0 and b = 0 (ctx holds: the quantified side conditions are vacuous) the base clauses
; force rg84(s, 0, 0, 0, 0) and rg87(s, 0, 0, 0, 0, 0), and the goal's pure part is false there -- b - 1 - x4 = -1,
; x3 = 0, and the conjunction's second conjunct needs b >= 1 or x4 != 0.
; Written by hand after the problem the predicate elimination leaves of the pigeonhole lemma's broken twin
; (DQpCSP/thrust_generated/lemma_count_pigeonhole_unsat_2026-10-16) when its definitions are merged; the
; conjunction is the merged definition's pure part.  A solver must never answer sat: a fixed point whose atoms
; were left undecided and kept was reported after a final check of the goal clause alone.
(set-logic HORN)
(define-fun-rec occ ((v0 Int) (v1 (Seq Int)) (v2 Int)) Int (ite (<= v2 0) 0 (+ (occ v0 v1 (- v2 1)) (ite (= (seq.nth v1 (- v2 1)) v0) 1 0))))
(declare-fun rg84 ((Seq Int) Int Int Int Int) Bool)
(declare-fun rg87 ((Seq Int) Int Int Int Int Int) Bool)
(define-fun ctx ((s (Seq Int)) (n Int) (b Int)) Bool (and (>= b 0) (>= n 0) (not (exists ((t Int)) (and (<= t (- n 1)) (<= (seq.nth s t) (- 1)) (>= t 0)))) (not (exists ((t Int)) (and (<= t (- b 1)) (>= (occ t s n) 2))))))
(assert (forall ((s (Seq Int)) (n Int) (b Int) (j Int)) (=> (and (ctx s n b) (<= j 0)) (rg84 s n b j 0))))
(assert (forall ((s (Seq Int)) (n Int) (b Int) (j Int)) (=> (and (ctx s n b) (<= j 0)) (rg87 s n b j 0 0))))
(assert (forall ((s (Seq Int)) (n Int) (b Int) (j Int) (r Int)) (=> (and (>= j 0) (< j n) (rg84 s n b j r)) (rg84 s n b (+ j 1) (ite (= (seq.nth s j) (- b 1)) (+ r 1) r)))))
(assert (forall ((s (Seq Int)) (n Int) (b Int) (j Int) (r Int) (q Int)) (=> (and (>= j 0) (< j n) (rg87 s n b j r q)) (rg87 s n b (+ j 1) (ite (< (seq.nth s j) b) (+ r 1) r) (ite (< (seq.nth s j) (- b 1)) (+ q 1) q)))))
(assert (forall ((s (Seq Int)) (n Int) (b Int) (x3 Int) (x4 Int) (x5 Int)) (=> (and (rg87 s n b n x4 x5) (rg84 s n b n x3) (ctx s n b)) (or (>= (- (- b 1) x4) 0) (>= x3 2) (and (or (< b 0) (< n 0) (>= (+ (- 1 b) x5) 0) (not (= (+ (- x3 x4) x5) 0)) (<= b 0)) (or (< b 0) (< n 0) (>= b 1) (not (= x4 0))))))))
(check-sat)
