; The three clauses of the open-constant example with c a universally quantified
; constant declared by declare-forall-fun and P declared by a plain declare-fun.
; A plain declare-fun depends by default only on the Bool-valued forall-funs, so
; P does NOT depend on c: the problem is "exists P. forall c", in which P(0) is
; forced (c = 0), then P(1) (c = 1), then refuted (c = 0).  Expected: unsat.
(set-logic DQHORN)
(declare-forall-fun c () Int)
(declare-fun P (Int) Bool)
(assert (=> (or (= c 0) (= c 1)) (P 0)))
(assert (=> (and (or (= c 1) (= c 2)) (P 0)) (P 1)))
(assert (=> (and (or (= c 0) (= c 2)) (P 1)) false))
(check-sat)
