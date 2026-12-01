; A recursive definition with many solutions (h(x) = h(x)) read by an unknown p that may depend on
; the universal constant v.  p(h(0)) holds and p(x) implies x = v, so h(0) = v for every v.  The
; defined symbol h is chosen once per model, before v, so no h fits: unsatisfiable.  With h chosen
; after v (h := lambda x. v, p := lambda x. x = v) it would be satisfiable; a sat answer is that
; reading.
(set-logic DQHORN)
(declare-forall-fun v () Int)
(define-fun-rec h ((x Int)) Int (h x))
(declare-dep-exists-fun p (v) (Int) Bool)
(assert (forall ((x Int)) (=> (= x (h 0)) (p x))))
(assert (forall ((x Int)) (=> (p x) (= x v))))
(check-sat)
