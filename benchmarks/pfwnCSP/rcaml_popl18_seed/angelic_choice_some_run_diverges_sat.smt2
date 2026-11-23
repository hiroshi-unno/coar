; Angelic non-determinism, partial correctness: SOME evaluation of
;
;   let rec loop x = let y = * in if y > 0 then loop (x + y) else ()
;
; diverges, i.e.  loop : (x :forall int) -> {u : unit | false}^{exists forall}  (some evaluation either
; diverges or returns a value satisfying false, so it diverges).  Hand-written; the constraint system the
; refinement type system of Unno, Satake and Terauchi, "Relatively Complete Refinement Type System for
; Verification of Higher-Order Non-deterministic Programs", POPL 2018, produces when every refinement is an
; unknown:
;   Inv(x)    the refinement of loop's argument (the invariant at a call);
;   Sk(x, y)  the Skolemisation predicate of the existential binding  y :exists int  made by T-Rnd (the body's
;             first qualifier is exists) and eliminated by T-Skolem.  T-Skolem's non-emptiness premise
;             Inv(x) => exists y. Sk(x, y)  is replaced by declaring Sk functional (total and single-valued in
;             its last argument), which implies it.
; Expected: sat, e.g. Inv(x) := true, Sk(x, y) := (y = 1).
(set-logic HORN)
(declare-fun Inv (Int) Bool)
(declare-fnp Sk (Int Int) Bool)
; entry: loop is called with any integer (its argument is bound universally)
(assert (forall ((x Int)) (Inv x)))
; then-branch: the recursive call  loop (x + y)  lies in the invariant
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (Sk x y) (> y 0)) (Inv (+ x y)))))
; else-branch: it returns (), which must satisfy false, so the chosen y never takes it
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (Sk x y) (not (> y 0))) false)))
(check-sat)
