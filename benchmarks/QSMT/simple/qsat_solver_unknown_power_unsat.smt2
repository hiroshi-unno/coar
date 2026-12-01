; Hand-written 2026-11-24 (in-house) as a reproducer of how MuCyc's QSAT solver ('-p smt')
; answers when Z3 answers unknown to one of its checks.  ^ is not SMT-LIB (the
; z3 4.x command line rejects it, cvc5 not checked): this tool's reader takes it
; as integer power and hands Z3's API a power term, on which Z3 answers unknown
; (incomplete arithmetic).  No standard input making Z3 answer unknown at once
; was found (cubes, products under div: decided; Fermat-like: no answer in 15 s).
; Unsat whatever 2^x denotes for a negative x: y = max(0, 2^x) refutes each x.
; Expected from MuCyc: unknown, with the solver's reason on stderr.
(set-logic NIA)
(assert (exists ((x Int)) (forall ((y Int)) (or (< y 0) (> (^ 2 x) y)))))
(check-sat)
