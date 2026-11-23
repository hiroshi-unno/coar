; QF_FP is a standard SMT-LIB logic name (the FloatingPoint theory), read like
; any other; z3 and cvc5 answer sat.
(set-logic QF_FP)
(declare-const p Bool)
(assert p)
(check-sat)
