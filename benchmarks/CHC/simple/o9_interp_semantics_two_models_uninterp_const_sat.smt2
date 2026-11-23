; Expected: sat.
;
; Two clauses over a constant `u`, the control for the twin whose second clause is an unconditional
; negative literal.  Under (set-logic HORN) a declare-fun whose result is not Bool declares a symbol
; to synthesise, so `u` is existentially quantified together with `P`; it is not an open term of the
; model.  `u := 1` with `P := false` answers both clauses.  The answer is sat under the universal
; reading too: `P(x) := (u = 0) /\ x = 0` satisfies both clauses whatever value `u` takes.
;
; A solution must hold in every model of the background theory, so an open term -- one whose value
; the theory does not fix, such as a division by zero -- is quantified universally along with the
; model; a constant meant to be universal is declared with declare-forall-fun.  Choosing a value for
; such a term is choosing the answer, which in a verification setting means proving a program
; correct on the strength of a decision the verifier made for its own convenience.
(set-logic HORN)
(declare-fun u () Int)
(declare-fun P (Int) Bool)
(assert (=> (= u 0) (P 0)))
(assert (=> (and (not (= u 0)) (P 0)) false))
(check-sat)
