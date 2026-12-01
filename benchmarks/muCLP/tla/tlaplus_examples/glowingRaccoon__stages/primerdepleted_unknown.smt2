; The problem "primerDepleted" of the TLA+ specification benchmarks/TLA/tlaplus-examples/glowingRaccoon__stages/stages.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-fun Good (Int Int Int Int Int Int Int Int Int) Bool)
(declare-fun H4 (Int Int Int Int Int Int Int Int Int) Bool)
(declare-fun H3 (Int Int Int Int Int Int Int Int Int) Bool)
(declare-fun H2 (Int Int Int Int Int Int Int Int Int) Bool)
(declare-fun H1 (Int Int Int Int Int Int Int Int Int) Bool)
(declare-fun mu () Bool)
(declare-fun nu () Bool)
(assert (forall ((DNA Int) (PRIMER Int))
  (=> true (Good DNA PRIMER 0 DNA 0 0 0 PRIMER 1))))
(assert (and mu
     (forall ((DNA Int)
              (PRIMER Int)
              (hybrid Int)
              (dna Int)
              (tee Int)
              (template Int)
              (cycle Int)
              (primer Int)
              (stage Int))
       (= (Good DNA PRIMER hybrid dna tee template cycle primer stage)
          (or (= primer 0)
              (H1 DNA PRIMER hybrid dna tee template cycle primer stage)
              (H2 DNA PRIMER hybrid dna tee template cycle primer stage)
              (H3 DNA PRIMER hybrid dna tee template cycle primer stage)
              (H4 DNA PRIMER hybrid dna tee template cycle primer stage))))))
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
       (= (H1 DNA PRIMER hybrid dna tee template cycle primer stage)
          (or (= primer 0)
              (and (or (exists ((tla_k__2__2 Int))
                         (and (and true
                                   (<= 1 tla_k__2__2)
                                   (<= tla_k__2__2
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (or (not (= 6 tee))
                                  (not (= (- primer tla_k__2__2) primer))
                                  (not (= dna dna))
                                  (not (= (- template tla_k__2__2) template))
                                  (not (= (+ hybrid tla_k__2__2) hybrid))
                                  (not (= 7 stage))
                                  (not (= cycle cycle)))))
                       (and (Good DNA
                                  PRIMER
                                  hybrid
                                  dna
                                  tee
                                  template
                                  cycle
                                  primer
                                  stage)
                            (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                                (Good DNA
                                      PRIMER
                                      0
                                      0
                                      3
                                      (+ template hybrid (* 2 dna))
                                      cycle
                                      (+ primer hybrid)
                                      4))
                            (=> (and (= tee 3) (= stage 4))
                                (Good DNA
                                      PRIMER
                                      hybrid
                                      dna
                                      0
                                      template
                                      cycle
                                      primer
                                      5))
                            (forall ((tla_k__1__1 Int))
                              (=> (and true
                                       (<= 1 tla_k__1__1)
                                       (<= tla_k__1__1
                                           (ite (< primer template)
                                                primer
                                                template))
                                       (= tee 0)
                                       (= stage 5))
                                  (Good DNA
                                        PRIMER
                                        (+ hybrid tla_k__1__1)
                                        dna
                                        6
                                        (- template tla_k__1__1)
                                        cycle
                                        (- primer tla_k__1__1)
                                        7)))
                            (=> (and (= tee 6) (= stage 7))
                                (Good DNA
                                      PRIMER
                                      0
                                      (+ dna hybrid)
                                      0
                                      template
                                      (+ cycle 1)
                                      primer
                                      2))))
                   (forall ((tla_k__2__2 Int))
                     (=> (and (and true
                                   (<= 1 tla_k__2__2)
                                   (<= tla_k__2__2
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (= tee 0)
                              (or (= stage 1) (= stage 2))
                              (= (+ hybrid tla_k__2__2) 0)
                              (= dna 0)
                              (= 6 3)
                              (= (- template tla_k__2__2)
                                 (+ template hybrid (* 2 dna)))
                              (= cycle cycle)
                              (= (- primer tla_k__2__2) (+ primer hybrid))
                              (= 7 4)
                              (or (not (= 6 tee))
                                  (not (= (- primer tla_k__2__2) primer))
                                  (not (= dna dna))
                                  (not (= (- template tla_k__2__2) template))
                                  (not (= (+ hybrid tla_k__2__2) hybrid))
                                  (not (= 7 stage))
                                  (not (= cycle cycle))))
                         (Good DNA
                               PRIMER
                               (+ hybrid tla_k__2__2)
                               dna
                               6
                               (- template tla_k__2__2)
                               cycle
                               (- primer tla_k__2__2)
                               7)))
                   (forall ((tla_k__2__2 Int))
                     (=> (and (and true
                                   (<= 1 tla_k__2__2)
                                   (<= tla_k__2__2
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (= tee 3)
                              (= stage 4)
                              (= (+ hybrid tla_k__2__2) hybrid)
                              (= dna dna)
                              (= 6 0)
                              (= (- template tla_k__2__2) template)
                              (= cycle cycle)
                              (= (- primer tla_k__2__2) primer)
                              (= 7 5)
                              (or (not (= 6 tee))
                                  (not (= (- primer tla_k__2__2) primer))
                                  (not (= dna dna))
                                  (not (= (- template tla_k__2__2) template))
                                  (not (= (+ hybrid tla_k__2__2) hybrid))
                                  (not (= 7 stage))
                                  (not (= cycle cycle))))
                         (Good DNA
                               PRIMER
                               (+ hybrid tla_k__2__2)
                               dna
                               6
                               (- template tla_k__2__2)
                               cycle
                               (- primer tla_k__2__2)
                               7)))
                   (forall ((tla_k__2__2 Int) (tla_k__1__1 Int))
                     (=> (and true
                              (<= 1 tla_k__2__2)
                              (<= tla_k__2__2
                                  (ite (< primer template) primer template))
                              (= tee 0)
                              (= stage 5)
                              true
                              (<= 1 tla_k__1__1)
                              (<= tla_k__1__1
                                  (ite (< primer template) primer template))
                              (= tee 0)
                              (= stage 5)
                              (= (+ hybrid tla_k__2__2) (+ hybrid tla_k__1__1))
                              (= dna dna)
                              (= 6 6)
                              (= (- template tla_k__2__2)
                                 (- template tla_k__1__1))
                              (= cycle cycle)
                              (= (- primer tla_k__2__2) (- primer tla_k__1__1))
                              (= 7 7)
                              (or (not (= 6 tee))
                                  (not (= (- primer tla_k__2__2) primer))
                                  (not (= dna dna))
                                  (not (= (- template tla_k__2__2) template))
                                  (not (= (+ hybrid tla_k__2__2) hybrid))
                                  (not (= 7 stage))
                                  (not (= cycle cycle))))
                         (Good DNA
                               PRIMER
                               (+ hybrid tla_k__2__2)
                               dna
                               6
                               (- template tla_k__2__2)
                               cycle
                               (- primer tla_k__2__2)
                               7)))
                   (forall ((tla_k__2__2 Int))
                     (=> (and (and true
                                   (<= 1 tla_k__2__2)
                                   (<= tla_k__2__2
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (= tee 6)
                              (= stage 7)
                              (= (+ hybrid tla_k__2__2) 0)
                              (= dna (+ dna hybrid))
                              (= 6 0)
                              (= (- template tla_k__2__2) template)
                              (= cycle (+ cycle 1))
                              (= (- primer tla_k__2__2) primer)
                              (= 7 2)
                              (or (not (= 6 tee))
                                  (not (= (- primer tla_k__2__2) primer))
                                  (not (= dna dna))
                                  (not (= (- template tla_k__2__2) template))
                                  (not (= (+ hybrid tla_k__2__2) hybrid))
                                  (not (= 7 stage))
                                  (not (= cycle cycle))))
                         (Good DNA
                               PRIMER
                               (+ hybrid tla_k__2__2)
                               dna
                               6
                               (- template tla_k__2__2)
                               cycle
                               (- primer tla_k__2__2)
                               7)))
                   (H1 DNA PRIMER hybrid dna tee template cycle primer stage)
                   (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                       (H1 DNA
                           PRIMER
                           0
                           0
                           3
                           (+ template hybrid (* 2 dna))
                           cycle
                           (+ primer hybrid)
                           4))
                   (=> (and (= tee 3) (= stage 4))
                       (H1 DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (forall ((tla_k__1__1 Int))
                     (=> (and true
                              (<= 1 tla_k__1__1)
                              (<= tla_k__1__1
                                  (ite (< primer template) primer template))
                              (= tee 0)
                              (= stage 5))
                         (H1 DNA
                             PRIMER
                             (+ hybrid tla_k__1__1)
                             dna
                             6
                             (- template tla_k__1__1)
                             cycle
                             (- primer tla_k__1__1)
                             7)))
                   (=> (and (= tee 6) (= stage 7))
                       (H1 DNA
                           PRIMER
                           0
                           (+ dna hybrid)
                           0
                           template
                           (+ cycle 1)
                           primer
                           2))))))))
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
       (= (H2 DNA PRIMER hybrid dna tee template cycle primer stage)
          (or (= primer 0)
              (and (or (and (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (or (not (= 3 tee))
                                (not (= (+ primer hybrid) primer))
                                (not (= 0 dna))
                                (not (= (+ template hybrid (* 2 dna)) template))
                                (not (= 0 hybrid))
                                (not (= 4 stage))
                                (not (= cycle cycle))))
                       (and (Good DNA
                                  PRIMER
                                  hybrid
                                  dna
                                  tee
                                  template
                                  cycle
                                  primer
                                  stage)
                            (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                                (Good DNA
                                      PRIMER
                                      0
                                      0
                                      3
                                      (+ template hybrid (* 2 dna))
                                      cycle
                                      (+ primer hybrid)
                                      4))
                            (=> (and (= tee 3) (= stage 4))
                                (Good DNA
                                      PRIMER
                                      hybrid
                                      dna
                                      0
                                      template
                                      cycle
                                      primer
                                      5))
                            (forall ((tla_k__1__1 Int))
                              (=> (and true
                                       (<= 1 tla_k__1__1)
                                       (<= tla_k__1__1
                                           (ite (< primer template)
                                                primer
                                                template))
                                       (= tee 0)
                                       (= stage 5))
                                  (Good DNA
                                        PRIMER
                                        (+ hybrid tla_k__1__1)
                                        dna
                                        6
                                        (- template tla_k__1__1)
                                        cycle
                                        (- primer tla_k__1__1)
                                        7)))
                            (=> (and (= tee 6) (= stage 7))
                                (Good DNA
                                      PRIMER
                                      0
                                      (+ dna hybrid)
                                      0
                                      template
                                      (+ cycle 1)
                                      primer
                                      2))))
                   (=> (and (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (= 0 0)
                            (= 0 0)
                            (= 3 3)
                            (= (+ template hybrid (* 2 dna))
                               (+ template hybrid (* 2 dna)))
                            (= cycle cycle)
                            (= (+ primer hybrid) (+ primer hybrid))
                            (= 4 4)
                            (or (not (= 3 tee))
                                (not (= (+ primer hybrid) primer))
                                (not (= 0 dna))
                                (not (= (+ template hybrid (* 2 dna)) template))
                                (not (= 0 hybrid))
                                (not (= 4 stage))
                                (not (= cycle cycle))))
                       (Good DNA
                             PRIMER
                             0
                             0
                             3
                             (+ template hybrid (* 2 dna))
                             cycle
                             (+ primer hybrid)
                             4))
                   (=> (and (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (and (= tee 3) (= stage 4))
                            (= 0 hybrid)
                            (= 0 dna)
                            (= 3 0)
                            (= (+ template hybrid (* 2 dna)) template)
                            (= cycle cycle)
                            (= (+ primer hybrid) primer)
                            (= 4 5)
                            (or (not (= 3 tee))
                                (not (= (+ primer hybrid) primer))
                                (not (= 0 dna))
                                (not (= (+ template hybrid (* 2 dna)) template))
                                (not (= 0 hybrid))
                                (not (= 4 stage))
                                (not (= cycle cycle))))
                       (Good DNA
                             PRIMER
                             0
                             0
                             3
                             (+ template hybrid (* 2 dna))
                             cycle
                             (+ primer hybrid)
                             4))
                   (forall ((tla_k__1__1 Int))
                     (=> (and (= tee 0)
                              (or (= stage 1) (= stage 2))
                              (and true
                                   (<= 1 tla_k__1__1)
                                   (<= tla_k__1__1
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (= 0 (+ hybrid tla_k__1__1))
                              (= 0 dna)
                              (= 3 6)
                              (= (+ template hybrid (* 2 dna))
                                 (- template tla_k__1__1))
                              (= cycle cycle)
                              (= (+ primer hybrid) (- primer tla_k__1__1))
                              (= 4 7)
                              (or (not (= 3 tee))
                                  (not (= (+ primer hybrid) primer))
                                  (not (= 0 dna))
                                  (not (= (+ template hybrid (* 2 dna))
                                          template))
                                  (not (= 0 hybrid))
                                  (not (= 4 stage))
                                  (not (= cycle cycle))))
                         (Good DNA
                               PRIMER
                               0
                               0
                               3
                               (+ template hybrid (* 2 dna))
                               cycle
                               (+ primer hybrid)
                               4)))
                   (=> (and (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (and (= tee 6) (= stage 7))
                            (= 0 0)
                            (= 0 (+ dna hybrid))
                            (= 3 0)
                            (= (+ template hybrid (* 2 dna)) template)
                            (= cycle (+ cycle 1))
                            (= (+ primer hybrid) primer)
                            (= 4 2)
                            (or (not (= 3 tee))
                                (not (= (+ primer hybrid) primer))
                                (not (= 0 dna))
                                (not (= (+ template hybrid (* 2 dna)) template))
                                (not (= 0 hybrid))
                                (not (= 4 stage))
                                (not (= cycle cycle))))
                       (Good DNA
                             PRIMER
                             0
                             0
                             3
                             (+ template hybrid (* 2 dna))
                             cycle
                             (+ primer hybrid)
                             4))
                   (H2 DNA PRIMER hybrid dna tee template cycle primer stage)
                   (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                       (H2 DNA
                           PRIMER
                           0
                           0
                           3
                           (+ template hybrid (* 2 dna))
                           cycle
                           (+ primer hybrid)
                           4))
                   (=> (and (= tee 3) (= stage 4))
                       (H2 DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (forall ((tla_k__1__1 Int))
                     (=> (and true
                              (<= 1 tla_k__1__1)
                              (<= tla_k__1__1
                                  (ite (< primer template) primer template))
                              (= tee 0)
                              (= stage 5))
                         (H2 DNA
                             PRIMER
                             (+ hybrid tla_k__1__1)
                             dna
                             6
                             (- template tla_k__1__1)
                             cycle
                             (- primer tla_k__1__1)
                             7)))
                   (=> (and (= tee 6) (= stage 7))
                       (H2 DNA
                           PRIMER
                           0
                           (+ dna hybrid)
                           0
                           template
                           (+ cycle 1)
                           primer
                           2))))))))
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
       (= (H3 DNA PRIMER hybrid dna tee template cycle primer stage)
          (or (= primer 0)
              (and (or (and (and (= tee 3) (= stage 4))
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= dna dna))
                                (not (= template template))
                                (not (= hybrid hybrid))
                                (not (= 5 stage))
                                (not (= cycle cycle))))
                       (and (Good DNA
                                  PRIMER
                                  hybrid
                                  dna
                                  tee
                                  template
                                  cycle
                                  primer
                                  stage)
                            (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                                (Good DNA
                                      PRIMER
                                      0
                                      0
                                      3
                                      (+ template hybrid (* 2 dna))
                                      cycle
                                      (+ primer hybrid)
                                      4))
                            (=> (and (= tee 3) (= stage 4))
                                (Good DNA
                                      PRIMER
                                      hybrid
                                      dna
                                      0
                                      template
                                      cycle
                                      primer
                                      5))
                            (forall ((tla_k__1__1 Int))
                              (=> (and true
                                       (<= 1 tla_k__1__1)
                                       (<= tla_k__1__1
                                           (ite (< primer template)
                                                primer
                                                template))
                                       (= tee 0)
                                       (= stage 5))
                                  (Good DNA
                                        PRIMER
                                        (+ hybrid tla_k__1__1)
                                        dna
                                        6
                                        (- template tla_k__1__1)
                                        cycle
                                        (- primer tla_k__1__1)
                                        7)))
                            (=> (and (= tee 6) (= stage 7))
                                (Good DNA
                                      PRIMER
                                      0
                                      (+ dna hybrid)
                                      0
                                      template
                                      (+ cycle 1)
                                      primer
                                      2))))
                   (=> (and (and (= tee 3) (= stage 4))
                            (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (= hybrid 0)
                            (= dna 0)
                            (= 0 3)
                            (= template (+ template hybrid (* 2 dna)))
                            (= cycle cycle)
                            (= primer (+ primer hybrid))
                            (= 5 4)
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= dna dna))
                                (not (= template template))
                                (not (= hybrid hybrid))
                                (not (= 5 stage))
                                (not (= cycle cycle))))
                       (Good DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (=> (and (and (= tee 3) (= stage 4))
                            (and (= tee 3) (= stage 4))
                            (= hybrid hybrid)
                            (= dna dna)
                            (= 0 0)
                            (= template template)
                            (= cycle cycle)
                            (= primer primer)
                            (= 5 5)
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= dna dna))
                                (not (= template template))
                                (not (= hybrid hybrid))
                                (not (= 5 stage))
                                (not (= cycle cycle))))
                       (Good DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (forall ((tla_k__1__1 Int))
                     (=> (and (= tee 3)
                              (= stage 4)
                              (and true
                                   (<= 1 tla_k__1__1)
                                   (<= tla_k__1__1
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (= hybrid (+ hybrid tla_k__1__1))
                              (= dna dna)
                              (= 0 6)
                              (= template (- template tla_k__1__1))
                              (= cycle cycle)
                              (= primer (- primer tla_k__1__1))
                              (= 5 7)
                              (or (not (= 0 tee))
                                  (not (= primer primer))
                                  (not (= dna dna))
                                  (not (= template template))
                                  (not (= hybrid hybrid))
                                  (not (= 5 stage))
                                  (not (= cycle cycle))))
                         (Good DNA PRIMER hybrid dna 0 template cycle primer 5)))
                   (=> (and (and (= tee 3) (= stage 4))
                            (and (= tee 6) (= stage 7))
                            (= hybrid 0)
                            (= dna (+ dna hybrid))
                            (= 0 0)
                            (= template template)
                            (= cycle (+ cycle 1))
                            (= primer primer)
                            (= 5 2)
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= dna dna))
                                (not (= template template))
                                (not (= hybrid hybrid))
                                (not (= 5 stage))
                                (not (= cycle cycle))))
                       (Good DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (H3 DNA PRIMER hybrid dna tee template cycle primer stage)
                   (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                       (H3 DNA
                           PRIMER
                           0
                           0
                           3
                           (+ template hybrid (* 2 dna))
                           cycle
                           (+ primer hybrid)
                           4))
                   (=> (and (= tee 3) (= stage 4))
                       (H3 DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (forall ((tla_k__1__1 Int))
                     (=> (and true
                              (<= 1 tla_k__1__1)
                              (<= tla_k__1__1
                                  (ite (< primer template) primer template))
                              (= tee 0)
                              (= stage 5))
                         (H3 DNA
                             PRIMER
                             (+ hybrid tla_k__1__1)
                             dna
                             6
                             (- template tla_k__1__1)
                             cycle
                             (- primer tla_k__1__1)
                             7)))
                   (=> (and (= tee 6) (= stage 7))
                       (H3 DNA
                           PRIMER
                           0
                           (+ dna hybrid)
                           0
                           template
                           (+ cycle 1)
                           primer
                           2))))))))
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
       (= (H4 DNA PRIMER hybrid dna tee template cycle primer stage)
          (or (= primer 0)
              (and (or (and (and (= tee 6) (= stage 7))
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= (+ dna hybrid) dna))
                                (not (= template template))
                                (not (= 0 hybrid))
                                (not (= 2 stage))
                                (not (= (+ cycle 1) cycle))))
                       (and (Good DNA
                                  PRIMER
                                  hybrid
                                  dna
                                  tee
                                  template
                                  cycle
                                  primer
                                  stage)
                            (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                                (Good DNA
                                      PRIMER
                                      0
                                      0
                                      3
                                      (+ template hybrid (* 2 dna))
                                      cycle
                                      (+ primer hybrid)
                                      4))
                            (=> (and (= tee 3) (= stage 4))
                                (Good DNA
                                      PRIMER
                                      hybrid
                                      dna
                                      0
                                      template
                                      cycle
                                      primer
                                      5))
                            (forall ((tla_k__1__1 Int))
                              (=> (and true
                                       (<= 1 tla_k__1__1)
                                       (<= tla_k__1__1
                                           (ite (< primer template)
                                                primer
                                                template))
                                       (= tee 0)
                                       (= stage 5))
                                  (Good DNA
                                        PRIMER
                                        (+ hybrid tla_k__1__1)
                                        dna
                                        6
                                        (- template tla_k__1__1)
                                        cycle
                                        (- primer tla_k__1__1)
                                        7)))
                            (=> (and (= tee 6) (= stage 7))
                                (Good DNA
                                      PRIMER
                                      0
                                      (+ dna hybrid)
                                      0
                                      template
                                      (+ cycle 1)
                                      primer
                                      2))))
                   (=> (and (and (= tee 6) (= stage 7))
                            (and (= tee 0) (or (= stage 1) (= stage 2)))
                            (= 0 0)
                            (= (+ dna hybrid) 0)
                            (= 0 3)
                            (= template (+ template hybrid (* 2 dna)))
                            (= (+ cycle 1) cycle)
                            (= primer (+ primer hybrid))
                            (= 2 4)
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= (+ dna hybrid) dna))
                                (not (= template template))
                                (not (= 0 hybrid))
                                (not (= 2 stage))
                                (not (= (+ cycle 1) cycle))))
                       (Good DNA
                             PRIMER
                             0
                             (+ dna hybrid)
                             0
                             template
                             (+ cycle 1)
                             primer
                             2))
                   (=> (and (and (= tee 6) (= stage 7))
                            (and (= tee 3) (= stage 4))
                            (= 0 hybrid)
                            (= (+ dna hybrid) dna)
                            (= 0 0)
                            (= template template)
                            (= (+ cycle 1) cycle)
                            (= primer primer)
                            (= 2 5)
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= (+ dna hybrid) dna))
                                (not (= template template))
                                (not (= 0 hybrid))
                                (not (= 2 stage))
                                (not (= (+ cycle 1) cycle))))
                       (Good DNA
                             PRIMER
                             0
                             (+ dna hybrid)
                             0
                             template
                             (+ cycle 1)
                             primer
                             2))
                   (forall ((tla_k__1__1 Int))
                     (=> (and (= tee 6)
                              (= stage 7)
                              (and true
                                   (<= 1 tla_k__1__1)
                                   (<= tla_k__1__1
                                       (ite (< primer template) primer template))
                                   (= tee 0)
                                   (= stage 5))
                              (= 0 (+ hybrid tla_k__1__1))
                              (= (+ dna hybrid) dna)
                              (= 0 6)
                              (= template (- template tla_k__1__1))
                              (= (+ cycle 1) cycle)
                              (= primer (- primer tla_k__1__1))
                              (= 2 7)
                              (or (not (= 0 tee))
                                  (not (= primer primer))
                                  (not (= (+ dna hybrid) dna))
                                  (not (= template template))
                                  (not (= 0 hybrid))
                                  (not (= 2 stage))
                                  (not (= (+ cycle 1) cycle))))
                         (Good DNA
                               PRIMER
                               0
                               (+ dna hybrid)
                               0
                               template
                               (+ cycle 1)
                               primer
                               2)))
                   (=> (and (and (= tee 6) (= stage 7))
                            (and (= tee 6) (= stage 7))
                            (= 0 0)
                            (= (+ dna hybrid) (+ dna hybrid))
                            (= 0 0)
                            (= template template)
                            (= (+ cycle 1) (+ cycle 1))
                            (= primer primer)
                            (= 2 2)
                            (or (not (= 0 tee))
                                (not (= primer primer))
                                (not (= (+ dna hybrid) dna))
                                (not (= template template))
                                (not (= 0 hybrid))
                                (not (= 2 stage))
                                (not (= (+ cycle 1) cycle))))
                       (Good DNA
                             PRIMER
                             0
                             (+ dna hybrid)
                             0
                             template
                             (+ cycle 1)
                             primer
                             2))
                   (H4 DNA PRIMER hybrid dna tee template cycle primer stage)
                   (=> (and (= tee 0) (or (= stage 1) (= stage 2)))
                       (H4 DNA
                           PRIMER
                           0
                           0
                           3
                           (+ template hybrid (* 2 dna))
                           cycle
                           (+ primer hybrid)
                           4))
                   (=> (and (= tee 3) (= stage 4))
                       (H4 DNA PRIMER hybrid dna 0 template cycle primer 5))
                   (forall ((tla_k__1__1 Int))
                     (=> (and true
                              (<= 1 tla_k__1__1)
                              (<= tla_k__1__1
                                  (ite (< primer template) primer template))
                              (= tee 0)
                              (= stage 5))
                         (H4 DNA
                             PRIMER
                             (+ hybrid tla_k__1__1)
                             dna
                             6
                             (- template tla_k__1__1)
                             cycle
                             (- primer tla_k__1__1)
                             7)))
                   (=> (and (= tee 6) (= stage 7))
                       (H4 DNA
                           PRIMER
                           0
                           (+ dna hybrid)
                           0
                           template
                           (+ cycle 1)
                           primer
                           2))))))))
(set-info :candidates (H1 ((DNA Int) (PRIMER Int) (hybrid Int) (dna Int) (tee Int) (template Int) (cycle Int) (primer Int) (stage Int)) ((or (= tee 6) (= tee 0) (= tee 3)) (>= primer 0) (>= dna 0) (>= template 0) (>= hybrid 0) (or (= stage 1) (= stage 5) (= stage 7) (= stage 2) (= stage 4)) (>= cycle 0))))
(set-info :candidates (H2 ((DNA Int) (PRIMER Int) (hybrid Int) (dna Int) (tee Int) (template Int) (cycle Int) (primer Int) (stage Int)) ((or (= tee 6) (= tee 0) (= tee 3)) (>= primer 0) (>= dna 0) (>= template 0) (>= hybrid 0) (or (= stage 1) (= stage 5) (= stage 7) (= stage 2) (= stage 4)) (>= cycle 0))))
(set-info :candidates (H3 ((DNA Int) (PRIMER Int) (hybrid Int) (dna Int) (tee Int) (template Int) (cycle Int) (primer Int) (stage Int)) ((or (= tee 6) (= tee 0) (= tee 3)) (>= primer 0) (>= dna 0) (>= template 0) (>= hybrid 0) (or (= stage 1) (= stage 5) (= stage 7) (= stage 2) (= stage 4)) (>= cycle 0))))
(set-info :candidates (H4 ((DNA Int) (PRIMER Int) (hybrid Int) (dna Int) (tee Int) (template Int) (cycle Int) (primer Int) (stage Int)) ((or (= tee 6) (= tee 0) (= tee 3)) (>= primer 0) (>= dna 0) (>= template 0) (>= hybrid 0) (or (= stage 1) (= stage 5) (= stage 7) (= stage 2) (= stage 4)) (>= cycle 0))))
(check-sat)
