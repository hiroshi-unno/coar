; Hand-written 2026-11-24 (in-house) as a reproducer of how MuCyc's QSAT solver ('-p smt')
; words a refusal: the twin of qsat_refuse_declared_seq_constant_sat.smt2 with
; s quantified, whose refusal names no declared constant.
; Sat: the disjunction holds for every x.
(set-logic ALL)
(assert (exists ((s (Seq Int))) (forall ((x Int)) (or (< x 0) (>= x 0) (= (seq.len s) x)))))
(check-sat)
