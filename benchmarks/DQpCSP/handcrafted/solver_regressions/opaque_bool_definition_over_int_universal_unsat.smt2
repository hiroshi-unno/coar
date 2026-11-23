; A Bool-valued definition reads an Int-valued universal function, and a plain Bool declare-fun
; follows it.  P's dependency set is the reader's default for a plain Bool declare-fun: every
; Bool-valued universal declared before it, here none, so P is one relation in each model, while
; the two clauses ask P = range(Y) for EVERY Y : Int -> Int (Y = 0 gives {0}, Y = 1 gives {1}).
; expected: unsat.
; Why it is here: the raced opaque-definitions probe replaced d by a universal function, which a
; plain Bool declare-fun's default dependency set then took in, so P could read it (P := d) and
; the probe's copy answered sat on this unsatisfiable input (2 of 3 runs, default configuration).
(set-logic HORN)
(declare-forall-fun Y (Int) Int)
(define-fun d ((x Int)) Bool (exists ((z Int)) (= (Y z) x)))
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (d x) (P x))))
(assert (forall ((x Int)) (=> (P x) (d x))))
(check-sat)
