; The SMT-LIB2 fixpoint format (mu/nu marker constants, read by -p muclp) with a declared candidate over a parameter
; that the predicate's body only passes on.  Inv d a holds when a[1] >= 0 along every run that replaces a cell of
; 1..2 by a[1] + a[2], a greatest fixpoint; from d = {1, 2} and a = 0 everywhere both cells stay non-negative, so the
; query is valid.  The invariant needed is "every cell in d is non-negative", which mentions d, the domain array,
; passed unchanged to every call of Inv: the optimizer removes that argument position as irrelevant, and the declared
; atom must reach Inv's unknown as the same fact with d's value, the closed array the query passes, substituted.
(declare-fun Inv ((Array Int Bool) (Array Int Int)) Bool)
(declare-fun nu () Bool)
(assert (Inv (lambda ((i Int)) (and (<= 1 i) (<= i 2))) ((as const (Array Int Int)) 0)))
(assert (and nu
  (forall ((d (Array Int Bool)) (a (Array Int Int)))
    (= (Inv d a)
       (and (>= (select a 1) 0)
            (forall ((k Int))
              (=> (and (<= 1 k) (<= k 2))
                  (Inv d (store a k (+ (select a 1) (select a 2)))))))))))
(set-info :candidates (Inv ((e (Array Int Bool)) (b (Array Int Int))) ((forall ((z Int)) (=> (select e z) (>= (select b z) 0))))))
(check-sat)
