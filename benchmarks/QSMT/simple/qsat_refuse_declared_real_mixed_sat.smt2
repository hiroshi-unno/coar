; Hand-written 2026-11-24 (in-house) as a reproducer of how MuCyc's QSAT solver ('-p smt')
; words a refusal caused by a declared constant: the declared Real r with a
; quantified Int mixes two arithmetic sorts, and the refusal names r.
; Sat with r = 1.
(set-logic ALL)
(declare-fun r () Real)
(assert (forall ((x Int)) (or (< x 0) (>= x 0) (> r 0.0))))
(check-sat)
