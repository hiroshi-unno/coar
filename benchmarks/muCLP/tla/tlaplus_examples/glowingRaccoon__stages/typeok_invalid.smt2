; The problem "TypeOK" of the TLA+ specification benchmarks/TLA/tlaplus-examples/glowingRaccoon__stages/stages.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-fun Inv (Int Int Int Int Int Int Int Int Int) Bool)
(declare-fun nu () Bool)
(assert (forall ((DNA Int) (PRIMER Int))
  (=> true (Inv DNA PRIMER 0 DNA 0 0 0 PRIMER 1))))
(assert (and nu
     (forall ((DNA Int)
              (PRIMER Int)
              (hybrid Int)
              (dna Int)
              (tee Int)
              (template Int)
              (cycle Int)
              (primer Int)
              (stage Int))
       (= (Inv DNA PRIMER hybrid dna tee template cycle primer stage)
          (and (or (= tee 6) (= tee 0) (= tee 3))
               (>= primer 0)
               (>= dna 0)
               (>= template 0)
               (>= hybrid 0)
               (or (= stage 1) (= stage 5) (= stage 7) (= stage 2) (= stage 4))
               (>= cycle 0)
               (Inv DNA PRIMER hybrid dna tee template cycle primer stage)
               (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                   (Inv DNA
                        PRIMER
                        0
                        0
                        3
                        (+ template hybrid (* 2 dna))
                        cycle
                        (+ primer hybrid)
                        4))
               (=> (and (= tee 3) (= stage 4))
                   (Inv DNA PRIMER hybrid dna 0 template cycle primer 5))
               (forall ((tla_k__1__1 Int))
                 (=> (and true
                          (<= 1 tla_k__1__1)
                          (<= tla_k__1__1
                              (ite (< primer template) primer template))
                          (= tee 0)
                          (= stage 5))
                     (Inv DNA
                          PRIMER
                          (+ hybrid tla_k__1__1)
                          dna
                          6
                          (- template tla_k__1__1)
                          cycle
                          (- primer tla_k__1__1)
                          7)))
               (=> (and (= tee 6) (= stage 7))
                   (Inv DNA
                        PRIMER
                        0
                        (+ dna hybrid)
                        0
                        template
                        (+ cycle 1)
                        primer
                        2)))))))
(set-info :candidates (Inv ((DNA Int) (PRIMER Int) (hybrid Int) (dna Int) (tee Int) (template Int) (cycle Int) (primer Int) (stage Int)) ((or (= tee 6) (= tee 0) (= tee 3)) (>= primer 0) (>= dna 0) (>= template 0) (>= hybrid 0) (or (= stage 1) (= stage 5) (= stage 7) (= stage 2) (= stage 4)) (>= cycle 0))))
(check-sat)
