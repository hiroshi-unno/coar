; A recursive definition with many solutions (h(x) = h(x): every function satisfies it) and a
; universally quantified constant v.  A defined symbol is chosen once per model, before the
; universal functions, so one h must give h(0) = v for every v, which none does: unsatisfiable.
; Choosing h after v (h := lambda x. v) would make it satisfiable; a sat answer is that reading.
(set-logic DQHORN)
(declare-forall-fun v () Int)
(define-fun-rec h ((x Int)) Int (h x))
(assert (= (h 0) v))
(check-sat)
