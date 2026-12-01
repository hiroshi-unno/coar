; Hand-written 2026-11-24 (in-house) as a reproducer of how MuCyc's QSAT solver ('-p smt')
; words a refusal caused by a declared constant: s is solved as existentially
; quantified in the outermost block, and the refusal says so and names s.
; Sat: the disjunction holds for every x.
(set-logic ALL)
(declare-fun s () (Seq Int))
(assert (forall ((x Int)) (or (< x 0) (>= x 0) (= (seq.len s) x))))
(check-sat)
