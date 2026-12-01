; Hand-written 2026-11-24 (in-house) as a reproducer of how MuCyc's QSAT solver ('-p smt')
; answers when Z3 answers unknown: the linear twin of
; qsat_solver_unknown_power_unsat.smt2, which Z3 decides, so MuCyc decides it.
; Unsat: y = max(0, 2x) refutes each x.
(set-logic LIA)
(assert (exists ((x Int)) (forall ((y Int)) (or (< y 0) (> (* 2 x) y)))))
(check-sat)
