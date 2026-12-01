; Expected: sat (P(n) := n >= 0).
;
; The query applies the selector hd to a list known, by its guard, not to be nil.  The guard is
; written as a recognizer, which a simplifier may turn into the disequality (not (= x nil)); a Horn
; engine that accepts a selector only behind a recognizer of its constructor then refuses the rule
; as using an uninterpreted function, and the answer is lost.  The selector is never applied to the
; wrong constructor here, so the problem has no interpretation-dependent term.
(set-logic HORN)
(declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))
(declare-fun P (Int) Bool)
(assert (forall ((n Int)) (=> (= n 0) (P n))))
(assert (forall ((n Int)) (=> (P n) (P (+ n 1)))))
(assert (forall ((n Int) (x Lst)) (=> (and (P n) (not ((_ is nil) x)) (= (hd x) n) (< (hd x) 0)) false)))
(check-sat)
