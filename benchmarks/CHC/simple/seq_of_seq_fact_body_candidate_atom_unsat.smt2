; expected: unsat
;
; Five sequences of integer sequences A, B, C, D, E and a counter n.  Write [t x] for the tail
; (seq.extract (x ++ [u]) 1 (seq.len x)) of x ++ [u], with u = [1, 2].  When every one of A..E is
; empty and n = 0, the fact's body holds (every tail is empty), so Q holds there; the step keeps
; A, and the goal demands [false] wherever Q holds with A empty.  No interpretation of Q avoids
; the goal: the answer is `unsat`.
;
; What the file pins: Z3's sequence theory (4.12.0 to the 5.3.4 nightly of 2026-11-02) answers
; [unsat] to the fact's body in its incremental core when the elements are themselves sequences.
; A solver that asks a candidate invariant's head against that body in a pushed solver context
; and reads the [unsat] as a proof keeps a candidate atom that excludes the
; goal, and answers `sat`.  The answer must never be `sat`.
(set-logic HORN)
(declare-fun Q ((Seq (Seq Int)) (Seq (Seq Int)) (Seq (Seq Int)) (Seq (Seq Int)) (Seq (Seq Int)) Int) Bool)
(define-fun u () (Seq Int) (seq.++ (seq.unit 1) (seq.unit 2)))
(define-fun t ((x (Seq (Seq Int)))) (Seq (Seq Int))
  (seq.extract (seq.++ x (seq.unit u)) 1 (seq.len x)))
(assert (forall ((A (Seq (Seq Int))) (B (Seq (Seq Int))) (C (Seq (Seq Int)))
                 (D (Seq (Seq Int))) (E (Seq (Seq Int))) (n Int))
  (=> (and (= n 0)
           (= (t A) (t B))
           (or (<= (seq.len B) 0) (= (seq.nth B 0) u))
           (or (<= (seq.len E) 0) (= (seq.nth E 0) u))
           (= (t C) (t E))
           (<= (seq.len D) 0)
           (= (t A) (t D))
           (= (t C) (t D)))
      (Q A B C D E n))))
(assert (forall ((A (Seq (Seq Int))) (B (Seq (Seq Int))) (C (Seq (Seq Int)))
                 (D (Seq (Seq Int))) (E (Seq (Seq Int))) (n Int))
  (=> (Q A B C D E n) (Q A B C D E (+ n 1)))))
(assert (forall ((A (Seq (Seq Int))) (B (Seq (Seq Int))) (C (Seq (Seq Int)))
                 (D (Seq (Seq Int))) (E (Seq (Seq Int))) (n Int))
  (=> (and (Q A B C D E n) (= (seq.len A) 0)) false)))
(check-sat)
