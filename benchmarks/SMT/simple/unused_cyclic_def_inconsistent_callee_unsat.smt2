; An unused recursive definition that calls an unused non-recursive one and
; is inconsistent with it.  Neither function is applied by the assertion.
; [g] is 1.0 above 5 and 0.0 elsewhere, so [f 6 = f 6 + 1] is required by the
; equation of [f]: no interpretation of [f] satisfies it, and the problem is
; unsatisfiable (a define-fun-rec asserts its equation for every argument,
; whether or not anything applies the function).  Reading [g] as an
; uninterpreted function instead (g = 0.0 everywhere) makes the equation of
; [f] satisfiable, so a solver that drops the definition of [g] while it
; keeps the cyclic [f] answers sat.  [g] returns a Real so that the whole
; environment is outside the Int/Bool full-equation family; [f] alone is in
; it.  The equations hold at 0, the only instance point the bodies and the
; assertion supply.
(set-logic ALL)
(define-fun-rec g ((x Int)) Real (ite (> x 5) 1.0 0.0))
(define-fun-rec f ((x Int)) Int (ite (> (g x) 0.5) (+ (f x) 1) (f x)))
(declare-const y Int)
(assert (> y 0))
(check-sat)
