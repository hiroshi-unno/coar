; The problem "TypeOK" of the TLA+ specification benchmarks/TLA/examples/DieHard.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-fun Inv (Int Int) Bool)
(declare-fun nu () Bool)
(assert (=> true (Inv 0 0)))
(assert (and nu
     (forall ((big Int) (small Int))
       (= (Inv big small)
          (and (<= 0 small)
               (<= small 3)
               (<= 0 big)
               (<= big 5)
               (Inv big small)
               (=> true (Inv big 3))
               (=> true (Inv 5 small))
               (=> true (Inv big 0))
               (=> true (Inv 0 small))
               (=> true
                   (Inv (ite (< (+ big small) 5) (+ big small) 5)
                        (- small
                           (- (ite (< (+ big small) 5) (+ big small) 5) big))))
               (=> true
                   (Inv (- big
                           (- (ite (< (+ big small) 3) (+ big small) 3) small))
                        (ite (< (+ big small) 3) (+ big small) 3))))))))
(set-info :candidates (Inv ((big Int) (small Int)) ((<= 0 small) (<= small 3) (<= 0 big) (<= big 5) (not (= big 4)))))
(check-sat)
