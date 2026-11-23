; A transition system written the way Z3 prints a clause: a chain of six nested `let`s, most with several
; bindings in parallel, whose later bindings reuse earlier ones more than once (a!1 twice, a!5 three times),
; with Boolean and integer bindings mixed, an `ite` on integers inside a binding, and one binding (a!15) that holds
; an application of the unknown predicate.  It is an input for checking that `let` inlining keeps a formula's
; meaning: a shared binding must be either kept or substituted at every use.
;
; Four Boolean state flags P Q R S are one-hot and rotate P -> Q -> R -> S -> P; the counter x grows by |d| or
; 2|d| at each step.  Satisfiable: inv(P,Q,R,S,x) := exactly one flag holds and x >= 0 is an inductive invariant
; that excludes the query's states.
(set-logic HORN)
(declare-fun inv (Bool Bool Bool Bool Int) Bool)
(assert (forall ((P Bool) (Q Bool) (R Bool) (S Bool) (x Int))
  (=> (and P (not Q) (not R) (not S) (= x 0)) (inv P Q R S x))))
(assert (forall ((P Bool) (Q Bool) (R Bool) (S Bool) (x Int)
                 (P1 Bool) (Q1 Bool) (R1 Bool) (S1 Bool) (x1 Int) (d Int))
  (let ((a!1 (ite (>= d 0) d (- d)))
        (a!2 (and (not Q) (not R)))
        (a!3 (or P Q)))
  (let ((a!4 (and a!2 (not S)))
        (a!5 (+ x a!1))
        (a!6 (or a!3 R)))
  (let ((a!7 (and P a!4))
        (a!8 (and (not P) Q (not R) (not S)))
        (a!9 (and (not a!6) S))
        (a!10 (and (not P) (not Q) R (not S))))
  (let ((a!11 (or a!7 a!8 a!10 a!9))
        (a!12 (and (= Q1 a!7) (= R1 a!8) (= S1 a!10) (= P1 a!9)))
        (a!13 (= x1 (ite a!7 a!5 (+ a!5 a!1)))))
  (let ((a!14 (and a!11 a!12 a!13 (>= a!5 x))))
  (let ((a!15 (and (inv P Q R S x) a!14)))
    (=> a!15 (inv P1 Q1 R1 S1 x1))))))))))
(assert (forall ((P Bool) (Q Bool) (R Bool) (S Bool) (x Int))
  (let ((b!1 (and P Q))
        (b!2 (and R S))
        (b!3 (< x 0))
        (b!4 (and (not P) (not Q) (not R) (not S))))
    (=> (and (inv P Q R S x) (or b!1 b!2 b!3 b!4)) false))))
(check-sat)
