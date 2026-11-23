; Angelic non-determinism, total correctness: SOME evaluation of
;
;   let rec down x = if x <= 0 then () else let y = * in down (x - y)
;
; terminates, i.e.  down : (x :forall int) -> {u : unit | true}^{exists exists}.  Hand-written; the
; constraint system the refinement type system of Unno, Satake and Terauchi, "Relatively Complete Refinement
; Type System for Verification of Higher-Order Non-deterministic Programs", POPL 2018, produces when every
; refinement is an unknown:
;   Inv(x)     the refinement of down's argument (the invariant at a call);
;   Sk(x, y)   the Skolemisation predicate of the existential binding  y :exists int  made by T-Rnd and
;              eliminated by T-Skolem; its non-emptiness premise  Inv(x) /\ x > 0 => exists y. Sk(x, y)  is
;              replaced by declaring Sk functional (total and single-valued in its last argument);
;   R(x, x')   T-Total's relation between the argument of a call and that of its recursive call, which
;              must be well-founded.
; Expected: sat, e.g. Inv(x) := true, Sk(x, y) := (y = 1), R(x, x') := (x > x' /\ x' >= 0).
(set-logic HORN)
(declare-fun Inv (Int) Bool)
(declare-fnp Sk (Int Int) Bool)
(declare-wfp R (Int Int) Bool)
; entry: down is called with any integer (its argument is bound universally)
(assert (forall ((x Int)) (Inv x)))
; the recursive call  down (x - y)  under the guard x > 0: it lies in the invariant ...
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (> x 0) (Sk x y)) (Inv (- x y)))))
; ... and in the well-founded relation (T-Total)
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (> x 0) (Sk x y)) (R x (- x y)))))
(check-sat)
