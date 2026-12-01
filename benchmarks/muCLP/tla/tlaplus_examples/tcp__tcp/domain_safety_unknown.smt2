; The problem "domain safety" of the TLA+ specification benchmarks/TLA/tlaplus-examples/tcp__tcp/tcp.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_sq1| 0)) (((tla_sq1_mk (tla_sq1_len_val Int) (tla_sq1_map_val (Array Int Int))))))
(declare-fun Inv
             ((Array Int Bool)
              (Array Int Bool)
              (Array Int Bool)
              (Array Int Bool)
              (Array Int |tla_sq1|)
              (Array Int Bool)
              (Array Int Int))
             Bool)
(declare-fun nu () Bool)
(assert (forall ((Peers (Array Int Bool)))
  (=> (and (exists ((tla_y__142 Int) (tla_y__141 Int))
             (and true
                  (= (select Peers tla_y__142) true)
                  true
                  (= (select Peers tla_y__141) true)
                  (not (= tla_y__142 tla_y__141))))
           (not (exists ((tla_y__140 Int) (tla_y__139 Int) (tla_y__138 Int))
                  (and true
                       (= (select Peers tla_y__140) true)
                       true
                       (= (select Peers tla_y__139) true)
                       true
                       (= (select Peers tla_y__138) true)
                       (not (= tla_y__140 tla_y__139))
                       (not (= tla_y__140 tla_y__138))
                       (not (= tla_y__139 tla_y__138))))))
      (=> true
          (Inv Peers
               Peers
               (lambda ((tla_p__1__77 Int))
                 (ite (select Peers tla_p__1__77) false false))
               Peers
               (lambda ((tla_p__3__78 Int))
                 (ite (select Peers tla_p__3__78)
                      (tla_sq1_mk 0 ((as const (Array Int Int)) 0))
                      (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
               Peers
               (lambda ((tla_p__2__79 Int))
                 (ite (select Peers tla_p__2__79) 16 0)))))))
(assert (and nu
     (forall ((Peers (Array Int Bool))
              (tcb__dom (Array Int Bool))
              (tcb__map (Array Int Bool))
              (network__dom (Array Int Bool))
              (network__map (Array Int
                                   |tla_sq1|))
              (connstate__dom (Array Int Bool))
              (connstate__map (Array Int Int)))
       (= (Inv Peers
               tcb__dom
               tcb__map
               network__dom
               network__map
               connstate__dom
               connstate__map)
          (=> (and (exists ((tla_y__142 Int) (tla_y__141 Int))
                     (and (and true (= (select Peers tla_y__142) true))
                          (and true (= (select Peers tla_y__141) true))
                          (not (= tla_y__142 tla_y__141))))
                   (not (exists ((tla_y__140 Int)
                                 (tla_y__139 Int)
                                 (tla_y__138 Int))
                          (and true
                               (= (select Peers tla_y__140) true)
                               true
                               (= (select Peers tla_y__139) true)
                               true
                               (= (select Peers tla_y__138) true)
                               (not (= tla_y__140 tla_y__139))
                               (not (= tla_y__140 tla_y__138))
                               (not (= tla_y__139 tla_y__138))))))
              (and (forall ((tla_remote__137 Int) (tla_local__136 Int))
                     (=> (and (and true (= (select Peers tla_local__136) true))
                              (and true (= (select Peers tla_remote__137) true))
                              (not (= tla_local__136 tla_remote__137)))
                         (= (select connstate__dom tla_local__136) true)))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__132)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__133)
                                                true))
                                        (not (= tla_local__10__132
                                                tla_remote__11__133)))
                                   (= (select connstate__map tla_local__10__132)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar81| Int))
                                (= (ite (= 2 |#tvar81|)
                                        9
                                        (ite (= 1 |#tvar81|) 8 0))
                                   (ite (and (<= 1 |#tvar81|)
                                             (<= |#tvar81|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__132))
                                                (- (+ |#tvar81| 1) 1))
                                        0))))
                         (=> (>= (tla_sq1_len_val (select network__map
                                                          tla_local__10__132))
                                 3)
                             (and (<= 1 3)
                                  (<= (tla_sq1_len_val (select network__map
                                                               tla_local__10__132))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__132)))))))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__132)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__133)
                                                true))
                                        (not (= tla_local__10__132
                                                tla_remote__11__133)))
                                   (= (select connstate__map tla_local__10__132)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar80| Int))
                                (= (ite (= 2 |#tvar80|)
                                        9
                                        (ite (= 1 |#tvar80|) 8 0))
                                   (ite (and (<= 1 |#tvar80|)
                                             (<= |#tvar80|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__132))
                                                (- (+ |#tvar80| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__132) true)))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__132)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__133)
                                                true))
                                        (not (= tla_local__10__132
                                                tla_remote__11__133)))
                                   (= (select connstate__map tla_local__10__132)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar79| Int))
                                (= (ite (= 2 |#tvar79|)
                                        9
                                        (ite (= 1 |#tvar79|) 8 0))
                                   (ite (and (<= 1 |#tvar79|)
                                             (<= |#tvar79|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__132))
                                                (- (+ |#tvar79| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__132) true)))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__132)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__133)
                                                true))
                                        (not (= tla_local__10__132
                                                tla_remote__11__133)))
                                   (= (select connstate__map tla_local__10__132)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar78| Int))
                                (= (ite (= 2 |#tvar78|)
                                        9
                                        (ite (= 1 |#tvar78|) 8 0))
                                   (ite (and (<= 1 |#tvar78|)
                                             (<= |#tvar78|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__132))
                                                (- (+ |#tvar78| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__133) true)))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__132)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__133)
                                           true))
                                   (not (= tla_local__10__132
                                           tla_remote__11__133)))
                              (= (select connstate__map tla_local__10__132) 11))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                              (store (store ((as const
                                                                                 (Array Int
                                                                                        Int))
                                                                              0)
                                                                            1
                                                                            8)
                                                                     2
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 2
                                                                   (store (store ((as const
                                                                                      (Array Int
                                                                                             Int))
                                                                                   0)
                                                                                 1
                                                                                 8)
                                                                          2
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__132)))))))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__132)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__133)
                                           true))
                                   (not (= tla_local__10__132
                                           tla_remote__11__133)))
                              (= (select connstate__map tla_local__10__132) 11))
                         (= (select network__dom tla_local__10__132) true)))
                   (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__132) true))
                              (and true
                                   (= (select Peers tla_remote__11__133) true))
                              (not (= tla_local__10__132 tla_remote__11__133)))
                         (= (select connstate__dom tla_local__10__132) true)))
                   (forall ((tla_remote__11__131 Int) (tla_local__10__130 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__130)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__131)
                                           true))
                                   (not (= tla_local__10__130
                                           tla_remote__11__131)))
                              (= (select connstate__map tla_local__10__130) 14))
                         (= (select tcb__dom tla_local__10__130) true)))
                   (forall ((tla_remote__11__131 Int) (tla_local__10__130 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__130) true))
                              (and true
                                   (= (select Peers tla_remote__11__131) true))
                              (not (= tla_local__10__130 tla_remote__11__131)))
                         (= (select connstate__dom tla_local__10__130) true)))
                   (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__126)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__127)
                                                true))
                                        (not (= tla_local__10__126
                                                tla_remote__11__127)))
                                   (= (select connstate__map tla_local__10__126)
                                      15))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar77| Int))
                                (= (ite (= 1 |#tvar77|) 9 0)
                                   (ite (and (<= 1 |#tvar77|)
                                             (<= |#tvar77|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__126))
                                                (- (+ |#tvar77| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__126))
                             1)))
                   (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__126)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__127)
                                                true))
                                        (not (= tla_local__10__126
                                                tla_remote__11__127)))
                                   (= (select connstate__map tla_local__10__126)
                                      15))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar76| Int))
                                (= (ite (= 1 |#tvar76|) 9 0)
                                   (ite (and (<= 1 |#tvar76|)
                                             (<= |#tvar76|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__126))
                                                (- (+ |#tvar76| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__126) true)))
                   (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__126)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__127)
                                           true))
                                   (not (= tla_local__10__126
                                           tla_remote__11__127)))
                              (= (select connstate__map tla_local__10__126) 15))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__126)))))))
                   (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__126)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__127)
                                           true))
                                   (not (= tla_local__10__126
                                           tla_remote__11__127)))
                              (= (select connstate__map tla_local__10__126) 15))
                         (= (select network__dom tla_local__10__126) true)))
                   (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__126) true))
                              (and true
                                   (= (select Peers tla_remote__11__127) true))
                              (not (= tla_local__10__126 tla_remote__11__127)))
                         (= (select connstate__dom tla_local__10__126) true)))
                   (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__122)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__123)
                                                true))
                                        (not (= tla_local__10__122
                                                tla_remote__11__123)))
                                   (= (select connstate__map tla_local__10__122)
                                      12))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar75| Int))
                                (= (ite (= 1 |#tvar75|) 9 0)
                                   (ite (and (<= 1 |#tvar75|)
                                             (<= |#tvar75|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__122))
                                                (- (+ |#tvar75| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__122))
                             1)))
                   (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__122)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__123)
                                                true))
                                        (not (= tla_local__10__122
                                                tla_remote__11__123)))
                                   (= (select connstate__map tla_local__10__122)
                                      12))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar74| Int))
                                (= (ite (= 1 |#tvar74|) 9 0)
                                   (ite (and (<= 1 |#tvar74|)
                                             (<= |#tvar74|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__122))
                                                (- (+ |#tvar74| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__122) true)))
                   (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__122)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__123)
                                           true))
                                   (not (= tla_local__10__122
                                           tla_remote__11__123)))
                              (= (select connstate__map tla_local__10__122) 12))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__122)))))))
                   (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__122)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__123)
                                           true))
                                   (not (= tla_local__10__122
                                           tla_remote__11__123)))
                              (= (select connstate__map tla_local__10__122) 12))
                         (= (select network__dom tla_local__10__122) true)))
                   (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__122) true))
                              (and true
                                   (= (select Peers tla_remote__11__123) true))
                              (not (= tla_local__10__122 tla_remote__11__123)))
                         (= (select connstate__dom tla_local__10__122) true)))
                   (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__118)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__119)
                                                true))
                                        (not (= tla_local__10__118
                                                tla_remote__11__119)))
                                   (= (select connstate__map tla_local__10__118)
                                      13))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar73| Int))
                                (= (ite (= 1 |#tvar73|) 8 0)
                                   (ite (and (<= 1 |#tvar73|)
                                             (<= |#tvar73|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__118))
                                                (- (+ |#tvar73| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__118))
                             1)))
                   (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__118)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__119)
                                                true))
                                        (not (= tla_local__10__118
                                                tla_remote__11__119)))
                                   (= (select connstate__map tla_local__10__118)
                                      13))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar72| Int))
                                (= (ite (= 1 |#tvar72|) 8 0)
                                   (ite (and (<= 1 |#tvar72|)
                                             (<= |#tvar72|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__118))
                                                (- (+ |#tvar72| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__118) true)))
                   (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__118)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__119)
                                                true))
                                        (not (= tla_local__10__118
                                                tla_remote__11__119)))
                                   (= (select connstate__map tla_local__10__118)
                                      13))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar71| Int))
                                (= (ite (= 1 |#tvar71|) 8 0)
                                   (ite (and (<= 1 |#tvar71|)
                                             (<= |#tvar71|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__118))
                                                (- (+ |#tvar71| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__119) true)))
                   (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__118)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__119)
                                           true))
                                   (not (= tla_local__10__118
                                           tla_remote__11__119)))
                              (= (select connstate__map tla_local__10__118) 13))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     8)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          8)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__118)))))))
                   (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__118)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__119)
                                           true))
                                   (not (= tla_local__10__118
                                           tla_remote__11__119)))
                              (= (select connstate__map tla_local__10__118) 13))
                         (= (select network__dom tla_local__10__118) true)))
                   (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__118) true))
                              (and true
                                   (= (select Peers tla_remote__11__119) true))
                              (not (= tla_local__10__118 tla_remote__11__119)))
                         (= (select connstate__dom tla_local__10__118) true)))
                   (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__114)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__115)
                                                true))
                                        (not (= tla_local__10__114
                                                tla_remote__11__115)))
                                   (= (select connstate__map tla_local__10__114)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar70| Int))
                                (= (ite (= 1 |#tvar70|) 9 0)
                                   (ite (and (<= 1 |#tvar70|)
                                             (<= |#tvar70|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__114))
                                                (- (+ |#tvar70| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__114))
                             1)))
                   (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__114)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__115)
                                                true))
                                        (not (= tla_local__10__114
                                                tla_remote__11__115)))
                                   (= (select connstate__map tla_local__10__114)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar69| Int))
                                (= (ite (= 1 |#tvar69|) 9 0)
                                   (ite (and (<= 1 |#tvar69|)
                                             (<= |#tvar69|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__114))
                                                (- (+ |#tvar69| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__114) true)))
                   (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__114)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__115)
                                           true))
                                   (not (= tla_local__10__114
                                           tla_remote__11__115)))
                              (= (select connstate__map tla_local__10__114) 11))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__114)))))))
                   (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__114)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__115)
                                           true))
                                   (not (= tla_local__10__114
                                           tla_remote__11__115)))
                              (= (select connstate__map tla_local__10__114) 11))
                         (= (select network__dom tla_local__10__114) true)))
                   (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__114) true))
                              (and true
                                   (= (select Peers tla_remote__11__115) true))
                              (not (= tla_local__10__114 tla_remote__11__115)))
                         (= (select connstate__dom tla_local__10__114) true)))
                   (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__110)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__111)
                                                true))
                                        (not (= tla_local__10__110
                                                tla_remote__11__111)))
                                   (= (select connstate__map tla_local__10__110)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar68| Int))
                                (= (ite (= 1 |#tvar68|) 8 0)
                                   (ite (and (<= 1 |#tvar68|)
                                             (<= |#tvar68|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__110))
                                                (- (+ |#tvar68| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__110))
                             1)))
                   (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__110)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__111)
                                                true))
                                        (not (= tla_local__10__110
                                                tla_remote__11__111)))
                                   (= (select connstate__map tla_local__10__110)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar67| Int))
                                (= (ite (= 1 |#tvar67|) 8 0)
                                   (ite (and (<= 1 |#tvar67|)
                                             (<= |#tvar67|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__110))
                                                (- (+ |#tvar67| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__110) true)))
                   (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__110)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__111)
                                                true))
                                        (not (= tla_local__10__110
                                                tla_remote__11__111)))
                                   (= (select connstate__map tla_local__10__110)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar66| Int))
                                (= (ite (= 1 |#tvar66|) 8 0)
                                   (ite (and (<= 1 |#tvar66|)
                                             (<= |#tvar66|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__110))
                                                (- (+ |#tvar66| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__111) true)))
                   (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__110)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__111)
                                           true))
                                   (not (= tla_local__10__110
                                           tla_remote__11__111)))
                              (= (select connstate__map tla_local__10__110) 11))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     8)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          8)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__110)))))))
                   (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__110)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__111)
                                           true))
                                   (not (= tla_local__10__110
                                           tla_remote__11__111)))
                              (= (select connstate__map tla_local__10__110) 11))
                         (= (select network__dom tla_local__10__110) true)))
                   (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__110) true))
                              (and true
                                   (= (select Peers tla_remote__11__111) true))
                              (not (= tla_local__10__110 tla_remote__11__111)))
                         (= (select connstate__dom tla_local__10__110) true)))
                   (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__106)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__107)
                                                true))
                                        (not (= tla_local__10__106
                                                tla_remote__11__107)))
                                   (= (select connstate__map tla_local__10__106)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar65| Int))
                                (= (ite (= 1 |#tvar65|) 8 0)
                                   (ite (and (<= 1 |#tvar65|)
                                             (<= |#tvar65|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__106))
                                                (- (+ |#tvar65| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__106))
                             1)))
                   (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__106)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__107)
                                                true))
                                        (not (= tla_local__10__106
                                                tla_remote__11__107)))
                                   (= (select connstate__map tla_local__10__106)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar64| Int))
                                (= (ite (= 1 |#tvar64|) 8 0)
                                   (ite (and (<= 1 |#tvar64|)
                                             (<= |#tvar64|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__106))
                                                (- (+ |#tvar64| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__106) true)))
                   (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__106)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__107)
                                                true))
                                        (not (= tla_local__10__106
                                                tla_remote__11__107)))
                                   (= (select connstate__map tla_local__10__106)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar63| Int))
                                (= (ite (= 1 |#tvar63|) 8 0)
                                   (ite (and (<= 1 |#tvar63|)
                                             (<= |#tvar63|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__106))
                                                (- (+ |#tvar63| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__107) true)))
                   (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__106)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__107)
                                           true))
                                   (not (= tla_local__10__106
                                           tla_remote__11__107)))
                              (= (select connstate__map tla_local__10__106) 5))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     8)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          8)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__106)))))))
                   (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__106)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__107)
                                           true))
                                   (not (= tla_local__10__106
                                           tla_remote__11__107)))
                              (= (select connstate__map tla_local__10__106) 5))
                         (= (select network__dom tla_local__10__106) true)))
                   (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__106) true))
                              (and true
                                   (= (select Peers tla_remote__11__107) true))
                              (not (= tla_local__10__106 tla_remote__11__107)))
                         (= (select connstate__dom tla_local__10__106) true)))
                   (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__102)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__103)
                                                true))
                                        (not (= tla_local__10__102
                                                tla_remote__11__103)))
                                   (= (select connstate__map tla_local__10__102)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar62| Int))
                                (= (ite (= 1 |#tvar62|) 1 0)
                                   (ite (and (<= 1 |#tvar62|)
                                             (<= |#tvar62|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__102))
                                                (- (+ |#tvar62| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__102))
                             1)))
                   (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__102)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__103)
                                                true))
                                        (not (= tla_local__10__102
                                                tla_remote__11__103)))
                                   (= (select connstate__map tla_local__10__102)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar61| Int))
                                (= (ite (= 1 |#tvar61|) 1 0)
                                   (ite (and (<= 1 |#tvar61|)
                                             (<= |#tvar61|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__102))
                                                (- (+ |#tvar61| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__102) true)))
                   (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers
                                                        tla_local__10__102)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__103)
                                                true))
                                        (not (= tla_local__10__102
                                                tla_remote__11__103)))
                                   (= (select connstate__map tla_local__10__102)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar60| Int))
                                (= (ite (= 1 |#tvar60|) 1 0)
                                   (ite (and (<= 1 |#tvar60|)
                                             (<= |#tvar60|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__102))
                                                (- (+ |#tvar60| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__103) true)))
                   (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__102)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__103)
                                           true))
                                   (not (= tla_local__10__102
                                           tla_remote__11__103)))
                              (= (select connstate__map tla_local__10__102) 7))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     1)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          1)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__102)))))))
                   (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__102)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__103)
                                           true))
                                   (not (= tla_local__10__102
                                           tla_remote__11__103)))
                              (= (select connstate__map tla_local__10__102) 7))
                         (= (select network__dom tla_local__10__102) true)))
                   (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__102) true))
                              (and true
                                   (= (select Peers tla_remote__11__103) true))
                              (not (= tla_local__10__102 tla_remote__11__103)))
                         (= (select connstate__dom tla_local__10__102) true)))
                   (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__98)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__99)
                                                true))
                                        (not (= tla_local__10__98
                                                tla_remote__11__99)))
                                   (= (select connstate__map tla_local__10__98)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              4)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                4)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar59| Int))
                                (= (ite (= 1 |#tvar59|) 4 0)
                                   (ite (and (<= 1 |#tvar59|)
                                             (<= |#tvar59|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              4)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                4)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__98))
                                                (- (+ |#tvar59| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__98))
                             1)))
                   (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__98)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__99)
                                                true))
                                        (not (= tla_local__10__98
                                                tla_remote__11__99)))
                                   (= (select connstate__map tla_local__10__98)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              4)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                4)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar58| Int))
                                (= (ite (= 1 |#tvar58|) 4 0)
                                   (ite (and (<= 1 |#tvar58|)
                                             (<= |#tvar58|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              4)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                4)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__98))
                                                (- (+ |#tvar58| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__98) true)))
                   (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__98)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__99)
                                           true))
                                   (not (= tla_local__10__98 tla_remote__11__99)))
                              (= (select connstate__map tla_local__10__98) 3))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     4)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          4)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__98)))))))
                   (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__98)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__99)
                                           true))
                                   (not (= tla_local__10__98 tla_remote__11__99)))
                              (= (select connstate__map tla_local__10__98) 3))
                         (= (select network__dom tla_local__10__98) true)))
                   (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__98) true))
                              (and true
                                   (= (select Peers tla_remote__11__99) true))
                              (not (= tla_local__10__98 tla_remote__11__99)))
                         (= (select connstate__dom tla_local__10__98) true)))
                   (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__94)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__95)
                                                true))
                                        (not (= tla_local__10__94
                                                tla_remote__11__95)))
                                   (= (select connstate__map tla_local__10__94)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar57| Int))
                                (= (ite (= 1 |#tvar57|) 6 0)
                                   (ite (and (<= 1 |#tvar57|)
                                             (<= |#tvar57|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__94))
                                                (- (+ |#tvar57| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__94))
                             1)))
                   (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__94)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__95)
                                                true))
                                        (not (= tla_local__10__94
                                                tla_remote__11__95)))
                                   (= (select connstate__map tla_local__10__94)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar56| Int))
                                (= (ite (= 1 |#tvar56|) 6 0)
                                   (ite (and (<= 1 |#tvar56|)
                                             (<= |#tvar56|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__94))
                                                (- (+ |#tvar56| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__94) true)))
                   (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__94)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__95)
                                           true))
                                   (not (= tla_local__10__94 tla_remote__11__95)))
                              (= (select connstate__map tla_local__10__94) 3))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     6)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          6)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__94)))))))
                   (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__94)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__95)
                                           true))
                                   (not (= tla_local__10__94 tla_remote__11__95)))
                              (= (select connstate__map tla_local__10__94) 3))
                         (= (select network__dom tla_local__10__94) true)))
                   (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__94) true))
                              (and true
                                   (= (select Peers tla_remote__11__95) true))
                              (not (= tla_local__10__94 tla_remote__11__95)))
                         (= (select connstate__dom tla_local__10__94) true)))
                   (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__90)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__91)
                                                true))
                                        (not (= tla_local__10__90
                                                tla_remote__11__91)))
                                   (= (select connstate__map tla_local__10__90)
                                      0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar55| Int))
                                (= (ite (= 1 |#tvar55|) 2 0)
                                   (ite (and (<= 1 |#tvar55|)
                                             (<= |#tvar55|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__90))
                                                (- (+ |#tvar55| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__90))
                             1)))
                   (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__90)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__91)
                                                true))
                                        (not (= tla_local__10__90
                                                tla_remote__11__91)))
                                   (= (select connstate__map tla_local__10__90)
                                      0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar54| Int))
                                (= (ite (= 1 |#tvar54|) 2 0)
                                   (ite (and (<= 1 |#tvar54|)
                                             (<= |#tvar54|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__90))
                                                (- (+ |#tvar54| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__90) true)))
                   (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__90)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__91)
                                                true))
                                        (not (= tla_local__10__90
                                                tla_remote__11__91)))
                                   (= (select connstate__map tla_local__10__90)
                                      0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar53| Int))
                                (= (ite (= 1 |#tvar53|) 2 0)
                                   (ite (and (<= 1 |#tvar53|)
                                             (<= |#tvar53|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__90))
                                                (- (+ |#tvar53| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__91) true)))
                   (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__90)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__91)
                                           true))
                                   (not (= tla_local__10__90 tla_remote__11__91)))
                              (= (select connstate__map tla_local__10__90) 0))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     2)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          2)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__90)))))))
                   (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__90)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__91)
                                           true))
                                   (not (= tla_local__10__90 tla_remote__11__91)))
                              (= (select connstate__map tla_local__10__90) 0))
                         (= (select network__dom tla_local__10__90) true)))
                   (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__90) true))
                              (and true
                                   (= (select Peers tla_remote__11__91) true))
                              (not (= tla_local__10__90 tla_remote__11__91)))
                         (= (select connstate__dom tla_local__10__90) true)))
                   (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__86)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__87)
                                                true))
                                        (not (= tla_local__10__86
                                                tla_remote__11__87)))
                                   (= (select connstate__map tla_local__10__86)
                                      0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar52| Int))
                                (= (ite (= 1 |#tvar52|) 1 0)
                                   (ite (and (<= 1 |#tvar52|)
                                             (<= |#tvar52|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__86))
                                                (- (+ |#tvar52| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__10__86))
                             1)))
                   (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__86)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__87)
                                                true))
                                        (not (= tla_local__10__86
                                                tla_remote__11__87)))
                                   (= (select connstate__map tla_local__10__86)
                                      0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar51| Int))
                                (= (ite (= 1 |#tvar51|) 1 0)
                                   (ite (and (<= 1 |#tvar51|)
                                             (<= |#tvar51|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__86))
                                                (- (+ |#tvar51| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__10__86) true)))
                   (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__10__86)
                                                true))
                                        (and true
                                             (= (select Peers
                                                        tla_remote__11__87)
                                                true))
                                        (not (= tla_local__10__86
                                                tla_remote__11__87)))
                                   (= (select connstate__map tla_local__10__86)
                                      0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar50| Int))
                                (= (ite (= 1 |#tvar50|) 1 0)
                                   (ite (and (<= 1 |#tvar50|)
                                             (<= |#tvar50|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__10__86))
                                                (- (+ |#tvar50| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__11__87) true)))
                   (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__86)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__87)
                                           true))
                                   (not (= tla_local__10__86 tla_remote__11__87)))
                              (= (select connstate__map tla_local__10__86) 0))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     1)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          1)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__10__86)))))))
                   (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__10__86)
                                           true))
                                   (and true
                                        (= (select Peers tla_remote__11__87)
                                           true))
                                   (not (= tla_local__10__86 tla_remote__11__87)))
                              (= (select connstate__map tla_local__10__86) 0))
                         (= (select network__dom tla_local__10__86) true)))
                   (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__10__86) true))
                              (and true
                                   (= (select Peers tla_remote__11__87) true))
                              (not (= tla_local__10__86 tla_remote__11__87)))
                         (= (select connstate__dom tla_local__10__86) true)))
                   (forall ((tla_remote__85 Int) (tla_local__84 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__84) true)
                                   (= (select network__map tla_local__84)
                                      (tla_sq1_mk 0
                                                  ((as const (Array Int Int)) 0))))
                              true
                              (= (select Peers tla_remote__85) true)
                              (= (select network__map tla_remote__85)
                                 (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
                         (= (select connstate__dom tla_local__84) true)))
                   (forall ((tla_remote__85 Int) (tla_local__84 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__84) true)
                                   (= (select network__map tla_local__84)
                                      (tla_sq1_mk 0
                                                  ((as const (Array Int Int)) 0))))
                              true
                              (= (select Peers tla_remote__85) true)
                              (= (select network__map tla_remote__85)
                                 (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
                         (= (select connstate__dom tla_remote__85) true)))
                   (forall ((tla_remote__85 Int) (tla_local__84 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__84) true)
                                   (= (select network__map tla_local__84)
                                      (tla_sq1_mk 0
                                                  ((as const (Array Int Int)) 0))))
                              (= (select Peers tla_remote__85) true))
                         (= (select network__dom tla_remote__85) true)))
                   (forall ((tla_local__84 Int))
                     (=> (= (select Peers tla_local__84) true)
                         (= (select network__dom tla_local__84) true)))
                   (forall ((tla_remote__9__76 Int) (tla_local__8__75 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__75) true))
                                   (and true
                                        (= (select Peers tla_remote__9__76)
                                           true))
                                   (not (= tla_local__8__75 tla_remote__9__76)))
                              (= (select connstate__map tla_local__8__75) 7))
                         (= (select network__dom tla_remote__9__76) true)))
                   (forall ((tla_remote__9__76 Int) (tla_local__8__75 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__75) true))
                              (and true
                                   (= (select Peers tla_remote__9__76) true))
                              (not (= tla_local__8__75 tla_remote__9__76)))
                         (= (select connstate__dom tla_local__8__75) true)))
                   (forall ((tla_remote__9__74 Int) (tla_local__8__73 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__73) true))
                                   (and true
                                        (= (select Peers tla_remote__9__74)
                                           true))
                                   (not (= tla_local__8__73 tla_remote__9__74)))
                              (= (select connstate__map tla_local__8__73) 10))
                         (= (select network__dom tla_remote__9__74) true)))
                   (forall ((tla_remote__9__74 Int) (tla_local__8__73 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__73) true))
                              (and true
                                   (= (select Peers tla_remote__9__74) true))
                              (not (= tla_local__8__73 tla_remote__9__74)))
                         (= (select connstate__dom tla_local__8__73) true)))
                   (forall ((tla_remote__9__72 Int) (tla_local__8__71 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__71) true))
                                   (and true
                                        (= (select Peers tla_remote__9__72)
                                           true))
                                   (not (= tla_local__8__71 tla_remote__9__72)))
                              (= (select connstate__map tla_local__8__71) 5))
                         (= (select network__dom tla_remote__9__72) true)))
                   (forall ((tla_remote__9__72 Int) (tla_local__8__71 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__71) true))
                              (and true
                                   (= (select Peers tla_remote__9__72) true))
                              (not (= tla_local__8__71 tla_remote__9__72)))
                         (= (select connstate__dom tla_local__8__71) true)))
                   (forall ((tla_remote__9__70 Int) (tla_local__8__69 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__69) true))
                              (and true
                                   (= (select Peers tla_remote__9__70) true))
                              (not (= tla_local__8__69 tla_remote__9__70)))
                         (= (select connstate__dom tla_local__8__69) true)))
                   (forall ((tla_remote__9__68 Int) (tla_local__8__67 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__67) true))
                                   (and true
                                        (= (select Peers tla_remote__9__68)
                                           true))
                                   (not (= tla_local__8__67 tla_remote__9__68)))
                              (= (select connstate__map tla_local__8__67) 3))
                         (= (select network__dom tla_remote__9__68) true)))
                   (forall ((tla_remote__9__68 Int) (tla_local__8__67 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__67) true))
                              (and true
                                   (= (select Peers tla_remote__9__68) true))
                              (not (= tla_local__8__67 tla_remote__9__68)))
                         (= (select connstate__dom tla_local__8__67) true)))
                   (forall ((tla_remote__9__66 Int) (tla_local__8__65 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__65) true))
                              (and true
                                   (= (select Peers tla_remote__9__66) true))
                              (not (= tla_local__8__65 tla_remote__9__66)))
                         (= (select connstate__dom tla_local__8__65) true)))
                   (forall ((tla_remote__9__64 Int) (tla_local__8__63 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__63) true))
                              (and true
                                   (= (select Peers tla_remote__9__64) true))
                              (not (= tla_local__8__63 tla_remote__9__64)))
                         (= (select connstate__dom tla_local__8__63) true)))
                   (forall ((tla_remote__9__62 Int) (tla_local__8__61 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__61) true))
                                   (and true
                                        (= (select Peers tla_remote__9__62)
                                           true))
                                   (not (= tla_local__8__61 tla_remote__9__62)))
                              (= (select connstate__map tla_local__8__61) 16))
                         (= (select network__dom tla_remote__9__62) true)))
                   (forall ((tla_remote__9__62 Int) (tla_local__8__61 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__8__61) true))
                              (and true
                                   (= (select Peers tla_remote__9__62) true))
                              (not (= tla_local__8__61 tla_remote__9__62)))
                         (= (select connstate__dom tla_local__8__61) true)))
                   (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__57) true))
                                   (and true
                                        (= (select Peers tla_remote__7__58)
                                           true))
                                   (not (= tla_local__6__57 tla_remote__7__58)))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar49| Int))
                                (= (ite (= 1 |#tvar49|) 6 0)
                                   (ite (and (<= 1 |#tvar49|)
                                             (<= |#tvar49|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__6__57))
                                                (- (+ |#tvar49| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__6__57))
                             1)))
                   (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__57) true))
                                   (and true
                                        (= (select Peers tla_remote__7__58)
                                           true))
                                   (not (= tla_local__6__57 tla_remote__7__58)))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar48| Int))
                                (= (ite (= 1 |#tvar48|) 6 0)
                                   (ite (and (<= 1 |#tvar48|)
                                             (<= |#tvar48|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__6__57))
                                                (- (+ |#tvar48| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__6__57) true)))
                   (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__6__57) true))
                              (and true
                                   (= (select Peers tla_remote__7__58) true))
                              (not (= tla_local__6__57 tla_remote__7__58)))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     6)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          6)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__6__57)))))))
                   (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__6__57) true))
                              (and true
                                   (= (select Peers tla_remote__7__58) true))
                              (not (= tla_local__6__57 tla_remote__7__58)))
                         (= (select network__dom tla_local__6__57) true)))
                   (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__53) true))
                                   (and true
                                        (= (select Peers tla_remote__7__54)
                                           true))
                                   (not (= tla_local__6__53 tla_remote__7__54)))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar47| Int))
                                (= (ite (= 1 |#tvar47|) 6 0)
                                   (ite (and (<= 1 |#tvar47|)
                                             (<= |#tvar47|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__6__53))
                                                (- (+ |#tvar47| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__6__53))
                             1)))
                   (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__53) true))
                                   (and true
                                        (= (select Peers tla_remote__7__54)
                                           true))
                                   (not (= tla_local__6__53 tla_remote__7__54)))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar46| Int))
                                (= (ite (= 1 |#tvar46|) 6 0)
                                   (ite (and (<= 1 |#tvar46|)
                                             (<= |#tvar46|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__6__53))
                                                (- (+ |#tvar46| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__6__53) true)))
                   (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__6__53) true))
                              (and true
                                   (= (select Peers tla_remote__7__54) true))
                              (not (= tla_local__6__53 tla_remote__7__54)))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     6)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          6)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__6__53)))))))
                   (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__6__53) true))
                              (and true
                                   (= (select Peers tla_remote__7__54) true))
                              (not (= tla_local__6__53 tla_remote__7__54)))
                         (= (select network__dom tla_local__6__53) true)))
                   (forall ((tla_remote__7__52 Int) (tla_local__6__51 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__51) true))
                                   (and true
                                        (= (select Peers tla_remote__7__52)
                                           true))
                                   (not (= tla_local__6__51 tla_remote__7__52)))
                              (= (select tcb__map tla_local__6__51) true))
                         (= (select network__dom tla_remote__7__52) true)))
                   (forall ((tla_remote__7__52 Int) (tla_local__6__51 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__6__51) true))
                              (and true
                                   (= (select Peers tla_remote__7__52) true))
                              (not (= tla_local__6__51 tla_remote__7__52)))
                         (= (select tcb__dom tla_local__6__51) true)))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__47)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__48)
                                                true))
                                        (not (= tla_local__4__47
                                                tla_remote__5__48)))
                                   (= (select connstate__map tla_local__4__47)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar45| Int))
                                (= (ite (= 2 |#tvar45|)
                                        9
                                        (ite (= 1 |#tvar45|) 8 0))
                                   (ite (and (<= 1 |#tvar45|)
                                             (<= |#tvar45|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__47))
                                                (- (+ |#tvar45| 1) 1))
                                        0))))
                         (=> (>= (tla_sq1_len_val (select network__map
                                                          tla_local__4__47))
                                 3)
                             (and (<= 1 3)
                                  (<= (tla_sq1_len_val (select network__map
                                                               tla_local__4__47))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__47)))))))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__47)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__48)
                                                true))
                                        (not (= tla_local__4__47
                                                tla_remote__5__48)))
                                   (= (select connstate__map tla_local__4__47)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar44| Int))
                                (= (ite (= 2 |#tvar44|)
                                        9
                                        (ite (= 1 |#tvar44|) 8 0))
                                   (ite (and (<= 1 |#tvar44|)
                                             (<= |#tvar44|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__47))
                                                (- (+ |#tvar44| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__47) true)))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__47)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__48)
                                                true))
                                        (not (= tla_local__4__47
                                                tla_remote__5__48)))
                                   (= (select connstate__map tla_local__4__47)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar43| Int))
                                (= (ite (= 2 |#tvar43|)
                                        9
                                        (ite (= 1 |#tvar43|) 8 0))
                                   (ite (and (<= 1 |#tvar43|)
                                             (<= |#tvar43|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__47))
                                                (- (+ |#tvar43| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__47) true)))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__47)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__48)
                                                true))
                                        (not (= tla_local__4__47
                                                tla_remote__5__48)))
                                   (= (select connstate__map tla_local__4__47)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar42| Int))
                                (= (ite (= 2 |#tvar42|)
                                        9
                                        (ite (= 1 |#tvar42|) 8 0))
                                   (ite (and (<= 1 |#tvar42|)
                                             (<= |#tvar42|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__47))
                                                (- (+ |#tvar42| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__48) true)))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__47) true))
                                   (and true
                                        (= (select Peers tla_remote__5__48)
                                           true))
                                   (not (= tla_local__4__47 tla_remote__5__48)))
                              (= (select connstate__map tla_local__4__47) 11))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                              (store (store ((as const
                                                                                 (Array Int
                                                                                        Int))
                                                                              0)
                                                                            1
                                                                            8)
                                                                     2
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 2
                                                                   (store (store ((as const
                                                                                      (Array Int
                                                                                             Int))
                                                                                   0)
                                                                                 1
                                                                                 8)
                                                                          2
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__47)))))))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__47) true))
                                   (and true
                                        (= (select Peers tla_remote__5__48)
                                           true))
                                   (not (= tla_local__4__47 tla_remote__5__48)))
                              (= (select connstate__map tla_local__4__47) 11))
                         (= (select network__dom tla_local__4__47) true)))
                   (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__47) true))
                              (and true
                                   (= (select Peers tla_remote__5__48) true))
                              (not (= tla_local__4__47 tla_remote__5__48)))
                         (= (select connstate__dom tla_local__4__47) true)))
                   (forall ((tla_remote__5__46 Int) (tla_local__4__45 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__45) true))
                                   (and true
                                        (= (select Peers tla_remote__5__46)
                                           true))
                                   (not (= tla_local__4__45 tla_remote__5__46)))
                              (= (select connstate__map tla_local__4__45) 14))
                         (= (select tcb__dom tla_local__4__45) true)))
                   (forall ((tla_remote__5__46 Int) (tla_local__4__45 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__45) true))
                              (and true
                                   (= (select Peers tla_remote__5__46) true))
                              (not (= tla_local__4__45 tla_remote__5__46)))
                         (= (select connstate__dom tla_local__4__45) true)))
                   (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__41)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__42)
                                                true))
                                        (not (= tla_local__4__41
                                                tla_remote__5__42)))
                                   (= (select connstate__map tla_local__4__41)
                                      15))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar41| Int))
                                (= (ite (= 1 |#tvar41|) 9 0)
                                   (ite (and (<= 1 |#tvar41|)
                                             (<= |#tvar41|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__41))
                                                (- (+ |#tvar41| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__41))
                             1)))
                   (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__41)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__42)
                                                true))
                                        (not (= tla_local__4__41
                                                tla_remote__5__42)))
                                   (= (select connstate__map tla_local__4__41)
                                      15))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar40| Int))
                                (= (ite (= 1 |#tvar40|) 9 0)
                                   (ite (and (<= 1 |#tvar40|)
                                             (<= |#tvar40|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__41))
                                                (- (+ |#tvar40| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__41) true)))
                   (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__41) true))
                                   (and true
                                        (= (select Peers tla_remote__5__42)
                                           true))
                                   (not (= tla_local__4__41 tla_remote__5__42)))
                              (= (select connstate__map tla_local__4__41) 15))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__41)))))))
                   (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__41) true))
                                   (and true
                                        (= (select Peers tla_remote__5__42)
                                           true))
                                   (not (= tla_local__4__41 tla_remote__5__42)))
                              (= (select connstate__map tla_local__4__41) 15))
                         (= (select network__dom tla_local__4__41) true)))
                   (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__41) true))
                              (and true
                                   (= (select Peers tla_remote__5__42) true))
                              (not (= tla_local__4__41 tla_remote__5__42)))
                         (= (select connstate__dom tla_local__4__41) true)))
                   (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__37)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__38)
                                                true))
                                        (not (= tla_local__4__37
                                                tla_remote__5__38)))
                                   (= (select connstate__map tla_local__4__37)
                                      12))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar39| Int))
                                (= (ite (= 1 |#tvar39|) 9 0)
                                   (ite (and (<= 1 |#tvar39|)
                                             (<= |#tvar39|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__37))
                                                (- (+ |#tvar39| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__37))
                             1)))
                   (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__37)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__38)
                                                true))
                                        (not (= tla_local__4__37
                                                tla_remote__5__38)))
                                   (= (select connstate__map tla_local__4__37)
                                      12))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar38| Int))
                                (= (ite (= 1 |#tvar38|) 9 0)
                                   (ite (and (<= 1 |#tvar38|)
                                             (<= |#tvar38|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__37))
                                                (- (+ |#tvar38| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__37) true)))
                   (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__37) true))
                                   (and true
                                        (= (select Peers tla_remote__5__38)
                                           true))
                                   (not (= tla_local__4__37 tla_remote__5__38)))
                              (= (select connstate__map tla_local__4__37) 12))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__37)))))))
                   (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__37) true))
                                   (and true
                                        (= (select Peers tla_remote__5__38)
                                           true))
                                   (not (= tla_local__4__37 tla_remote__5__38)))
                              (= (select connstate__map tla_local__4__37) 12))
                         (= (select network__dom tla_local__4__37) true)))
                   (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__37) true))
                              (and true
                                   (= (select Peers tla_remote__5__38) true))
                              (not (= tla_local__4__37 tla_remote__5__38)))
                         (= (select connstate__dom tla_local__4__37) true)))
                   (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__33)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__34)
                                                true))
                                        (not (= tla_local__4__33
                                                tla_remote__5__34)))
                                   (= (select connstate__map tla_local__4__33)
                                      13))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar37| Int))
                                (= (ite (= 1 |#tvar37|) 8 0)
                                   (ite (and (<= 1 |#tvar37|)
                                             (<= |#tvar37|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__33))
                                                (- (+ |#tvar37| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__33))
                             1)))
                   (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__33)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__34)
                                                true))
                                        (not (= tla_local__4__33
                                                tla_remote__5__34)))
                                   (= (select connstate__map tla_local__4__33)
                                      13))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar36| Int))
                                (= (ite (= 1 |#tvar36|) 8 0)
                                   (ite (and (<= 1 |#tvar36|)
                                             (<= |#tvar36|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__33))
                                                (- (+ |#tvar36| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__33) true)))
                   (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__33)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__34)
                                                true))
                                        (not (= tla_local__4__33
                                                tla_remote__5__34)))
                                   (= (select connstate__map tla_local__4__33)
                                      13))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar35| Int))
                                (= (ite (= 1 |#tvar35|) 8 0)
                                   (ite (and (<= 1 |#tvar35|)
                                             (<= |#tvar35|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__33))
                                                (- (+ |#tvar35| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__34) true)))
                   (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__33) true))
                                   (and true
                                        (= (select Peers tla_remote__5__34)
                                           true))
                                   (not (= tla_local__4__33 tla_remote__5__34)))
                              (= (select connstate__map tla_local__4__33) 13))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     8)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          8)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__33)))))))
                   (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__33) true))
                                   (and true
                                        (= (select Peers tla_remote__5__34)
                                           true))
                                   (not (= tla_local__4__33 tla_remote__5__34)))
                              (= (select connstate__map tla_local__4__33) 13))
                         (= (select network__dom tla_local__4__33) true)))
                   (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__33) true))
                              (and true
                                   (= (select Peers tla_remote__5__34) true))
                              (not (= tla_local__4__33 tla_remote__5__34)))
                         (= (select connstate__dom tla_local__4__33) true)))
                   (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__29)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__30)
                                                true))
                                        (not (= tla_local__4__29
                                                tla_remote__5__30)))
                                   (= (select connstate__map tla_local__4__29)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar34| Int))
                                (= (ite (= 1 |#tvar34|) 9 0)
                                   (ite (and (<= 1 |#tvar34|)
                                             (<= |#tvar34|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__29))
                                                (- (+ |#tvar34| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__29))
                             1)))
                   (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__29)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__30)
                                                true))
                                        (not (= tla_local__4__29
                                                tla_remote__5__30)))
                                   (= (select connstate__map tla_local__4__29)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar33| Int))
                                (= (ite (= 1 |#tvar33|) 9 0)
                                   (ite (and (<= 1 |#tvar33|)
                                             (<= |#tvar33|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__29))
                                                (- (+ |#tvar33| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__29) true)))
                   (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__29) true))
                                   (and true
                                        (= (select Peers tla_remote__5__30)
                                           true))
                                   (not (= tla_local__4__29 tla_remote__5__30)))
                              (= (select connstate__map tla_local__4__29) 11))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     9)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          9)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__29)))))))
                   (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__29) true))
                                   (and true
                                        (= (select Peers tla_remote__5__30)
                                           true))
                                   (not (= tla_local__4__29 tla_remote__5__30)))
                              (= (select connstate__map tla_local__4__29) 11))
                         (= (select network__dom tla_local__4__29) true)))
                   (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__29) true))
                              (and true
                                   (= (select Peers tla_remote__5__30) true))
                              (not (= tla_local__4__29 tla_remote__5__30)))
                         (= (select connstate__dom tla_local__4__29) true)))
                   (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__25)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__26)
                                                true))
                                        (not (= tla_local__4__25
                                                tla_remote__5__26)))
                                   (= (select connstate__map tla_local__4__25)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar32| Int))
                                (= (ite (= 1 |#tvar32|) 8 0)
                                   (ite (and (<= 1 |#tvar32|)
                                             (<= |#tvar32|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__25))
                                                (- (+ |#tvar32| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__25))
                             1)))
                   (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__25)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__26)
                                                true))
                                        (not (= tla_local__4__25
                                                tla_remote__5__26)))
                                   (= (select connstate__map tla_local__4__25)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar31| Int))
                                (= (ite (= 1 |#tvar31|) 8 0)
                                   (ite (and (<= 1 |#tvar31|)
                                             (<= |#tvar31|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__25))
                                                (- (+ |#tvar31| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__25) true)))
                   (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__25)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__26)
                                                true))
                                        (not (= tla_local__4__25
                                                tla_remote__5__26)))
                                   (= (select connstate__map tla_local__4__25)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar30| Int))
                                (= (ite (= 1 |#tvar30|) 8 0)
                                   (ite (and (<= 1 |#tvar30|)
                                             (<= |#tvar30|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__25))
                                                (- (+ |#tvar30| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__26) true)))
                   (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__25) true))
                                   (and true
                                        (= (select Peers tla_remote__5__26)
                                           true))
                                   (not (= tla_local__4__25 tla_remote__5__26)))
                              (= (select connstate__map tla_local__4__25) 11))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     8)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          8)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__25)))))))
                   (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__25) true))
                                   (and true
                                        (= (select Peers tla_remote__5__26)
                                           true))
                                   (not (= tla_local__4__25 tla_remote__5__26)))
                              (= (select connstate__map tla_local__4__25) 11))
                         (= (select network__dom tla_local__4__25) true)))
                   (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__25) true))
                              (and true
                                   (= (select Peers tla_remote__5__26) true))
                              (not (= tla_local__4__25 tla_remote__5__26)))
                         (= (select connstate__dom tla_local__4__25) true)))
                   (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__21)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__22)
                                                true))
                                        (not (= tla_local__4__21
                                                tla_remote__5__22)))
                                   (= (select connstate__map tla_local__4__21)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar29| Int))
                                (= (ite (= 1 |#tvar29|) 8 0)
                                   (ite (and (<= 1 |#tvar29|)
                                             (<= |#tvar29|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__21))
                                                (- (+ |#tvar29| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__21))
                             1)))
                   (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__21)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__22)
                                                true))
                                        (not (= tla_local__4__21
                                                tla_remote__5__22)))
                                   (= (select connstate__map tla_local__4__21)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar28| Int))
                                (= (ite (= 1 |#tvar28|) 8 0)
                                   (ite (and (<= 1 |#tvar28|)
                                             (<= |#tvar28|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__21))
                                                (- (+ |#tvar28| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__21) true)))
                   (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__21)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__22)
                                                true))
                                        (not (= tla_local__4__21
                                                tla_remote__5__22)))
                                   (= (select connstate__map tla_local__4__21)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar27| Int))
                                (= (ite (= 1 |#tvar27|) 8 0)
                                   (ite (and (<= 1 |#tvar27|)
                                             (<= |#tvar27|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__21))
                                                (- (+ |#tvar27| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__22) true)))
                   (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__21) true))
                                   (and true
                                        (= (select Peers tla_remote__5__22)
                                           true))
                                   (not (= tla_local__4__21 tla_remote__5__22)))
                              (= (select connstate__map tla_local__4__21) 5))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     8)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          8)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__21)))))))
                   (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__21) true))
                                   (and true
                                        (= (select Peers tla_remote__5__22)
                                           true))
                                   (not (= tla_local__4__21 tla_remote__5__22)))
                              (= (select connstate__map tla_local__4__21) 5))
                         (= (select network__dom tla_local__4__21) true)))
                   (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__21) true))
                              (and true
                                   (= (select Peers tla_remote__5__22) true))
                              (not (= tla_local__4__21 tla_remote__5__22)))
                         (= (select connstate__dom tla_local__4__21) true)))
                   (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__17)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__18)
                                                true))
                                        (not (= tla_local__4__17
                                                tla_remote__5__18)))
                                   (= (select connstate__map tla_local__4__17)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar26| Int))
                                (= (ite (= 1 |#tvar26|) 1 0)
                                   (ite (and (<= 1 |#tvar26|)
                                             (<= |#tvar26|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__17))
                                                (- (+ |#tvar26| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__17))
                             1)))
                   (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__17)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__18)
                                                true))
                                        (not (= tla_local__4__17
                                                tla_remote__5__18)))
                                   (= (select connstate__map tla_local__4__17)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar25| Int))
                                (= (ite (= 1 |#tvar25|) 1 0)
                                   (ite (and (<= 1 |#tvar25|)
                                             (<= |#tvar25|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__17))
                                                (- (+ |#tvar25| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__17) true)))
                   (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__17)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__18)
                                                true))
                                        (not (= tla_local__4__17
                                                tla_remote__5__18)))
                                   (= (select connstate__map tla_local__4__17)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar24| Int))
                                (= (ite (= 1 |#tvar24|) 1 0)
                                   (ite (and (<= 1 |#tvar24|)
                                             (<= |#tvar24|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__17))
                                                (- (+ |#tvar24| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__18) true)))
                   (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__17) true))
                                   (and true
                                        (= (select Peers tla_remote__5__18)
                                           true))
                                   (not (= tla_local__4__17 tla_remote__5__18)))
                              (= (select connstate__map tla_local__4__17) 7))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     1)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          1)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__17)))))))
                   (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__17) true))
                                   (and true
                                        (= (select Peers tla_remote__5__18)
                                           true))
                                   (not (= tla_local__4__17 tla_remote__5__18)))
                              (= (select connstate__map tla_local__4__17) 7))
                         (= (select network__dom tla_local__4__17) true)))
                   (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__17) true))
                              (and true
                                   (= (select Peers tla_remote__5__18) true))
                              (not (= tla_local__4__17 tla_remote__5__18)))
                         (= (select connstate__dom tla_local__4__17) true)))
                   (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__13)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__14)
                                                true))
                                        (not (= tla_local__4__13
                                                tla_remote__5__14)))
                                   (= (select connstate__map tla_local__4__13)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              4)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                4)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar23| Int))
                                (= (ite (= 1 |#tvar23|) 4 0)
                                   (ite (and (<= 1 |#tvar23|)
                                             (<= |#tvar23|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              4)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                4)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__13))
                                                (- (+ |#tvar23| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__13))
                             1)))
                   (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__13)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__14)
                                                true))
                                        (not (= tla_local__4__13
                                                tla_remote__5__14)))
                                   (= (select connstate__map tla_local__4__13)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              4)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                4)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar22| Int))
                                (= (ite (= 1 |#tvar22|) 4 0)
                                   (ite (and (<= 1 |#tvar22|)
                                             (<= |#tvar22|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              4)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                4)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__13))
                                                (- (+ |#tvar22| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__13) true)))
                   (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__13) true))
                                   (and true
                                        (= (select Peers tla_remote__5__14)
                                           true))
                                   (not (= tla_local__4__13 tla_remote__5__14)))
                              (= (select connstate__map tla_local__4__13) 3))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     4)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          4)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__13)))))))
                   (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__13) true))
                                   (and true
                                        (= (select Peers tla_remote__5__14)
                                           true))
                                   (not (= tla_local__4__13 tla_remote__5__14)))
                              (= (select connstate__map tla_local__4__13) 3))
                         (= (select network__dom tla_local__4__13) true)))
                   (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
                     (=> (and (and true
                                   (= (select Peers tla_local__4__13) true))
                              (and true
                                   (= (select Peers tla_remote__5__14) true))
                              (not (= tla_local__4__13 tla_remote__5__14)))
                         (= (select connstate__dom tla_local__4__13) true)))
                   (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__9)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__10)
                                                true))
                                        (not (= tla_local__4__9
                                                tla_remote__5__10)))
                                   (= (select connstate__map tla_local__4__9) 3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar21| Int))
                                (= (ite (= 1 |#tvar21|) 6 0)
                                   (ite (and (<= 1 |#tvar21|)
                                             (<= |#tvar21|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__9))
                                                (- (+ |#tvar21| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__9))
                             1)))
                   (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__9)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__10)
                                                true))
                                        (not (= tla_local__4__9
                                                tla_remote__5__10)))
                                   (= (select connstate__map tla_local__4__9) 3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar20| Int))
                                (= (ite (= 1 |#tvar20|) 6 0)
                                   (ite (and (<= 1 |#tvar20|)
                                             (<= |#tvar20|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__9))
                                                (- (+ |#tvar20| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__9) true)))
                   (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__9) true))
                                   (and true
                                        (= (select Peers tla_remote__5__10)
                                           true))
                                   (not (= tla_local__4__9 tla_remote__5__10)))
                              (= (select connstate__map tla_local__4__9) 3))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     6)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          6)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__9)))))))
                   (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__9) true))
                                   (and true
                                        (= (select Peers tla_remote__5__10)
                                           true))
                                   (not (= tla_local__4__9 tla_remote__5__10)))
                              (= (select connstate__map tla_local__4__9) 3))
                         (= (select network__dom tla_local__4__9) true)))
                   (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
                     (=> (and (and true (= (select Peers tla_local__4__9) true))
                              (and true
                                   (= (select Peers tla_remote__5__10) true))
                              (not (= tla_local__4__9 tla_remote__5__10)))
                         (= (select connstate__dom tla_local__4__9) true)))
                   (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__5)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__6)
                                                true))
                                        (not (= tla_local__4__5
                                                tla_remote__5__6)))
                                   (= (select connstate__map tla_local__4__5) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar19| Int))
                                (= (ite (= 1 |#tvar19|) 2 0)
                                   (ite (and (<= 1 |#tvar19|)
                                             (<= |#tvar19|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__5))
                                                (- (+ |#tvar19| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__5))
                             1)))
                   (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__5)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__6)
                                                true))
                                        (not (= tla_local__4__5
                                                tla_remote__5__6)))
                                   (= (select connstate__map tla_local__4__5) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar18| Int))
                                (= (ite (= 1 |#tvar18|) 2 0)
                                   (ite (and (<= 1 |#tvar18|)
                                             (<= |#tvar18|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__5))
                                                (- (+ |#tvar18| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__5) true)))
                   (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__5)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__6)
                                                true))
                                        (not (= tla_local__4__5
                                                tla_remote__5__6)))
                                   (= (select connstate__map tla_local__4__5) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar17| Int))
                                (= (ite (= 1 |#tvar17|) 2 0)
                                   (ite (and (<= 1 |#tvar17|)
                                             (<= |#tvar17|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__5))
                                                (- (+ |#tvar17| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__6) true)))
                   (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__5) true))
                                   (and true
                                        (= (select Peers tla_remote__5__6) true))
                                   (not (= tla_local__4__5 tla_remote__5__6)))
                              (= (select connstate__map tla_local__4__5) 0))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     2)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          2)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__5)))))))
                   (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__5) true))
                                   (and true
                                        (= (select Peers tla_remote__5__6) true))
                                   (not (= tla_local__4__5 tla_remote__5__6)))
                              (= (select connstate__map tla_local__4__5) 0))
                         (= (select network__dom tla_local__4__5) true)))
                   (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
                     (=> (and (and true (= (select Peers tla_local__4__5) true))
                              (and true
                                   (= (select Peers tla_remote__5__6) true))
                              (not (= tla_local__4__5 tla_remote__5__6)))
                         (= (select connstate__dom tla_local__4__5) true)))
                   (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__1)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__2)
                                                true))
                                        (not (= tla_local__4__1
                                                tla_remote__5__2)))
                                   (= (select connstate__map tla_local__4__1) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar16| Int))
                                (= (ite (= 1 |#tvar16|) 1 0)
                                   (ite (and (<= 1 |#tvar16|)
                                             (<= |#tvar16|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__1))
                                                (- (+ |#tvar16| 1) 1))
                                        0))))
                         (>= (tla_sq1_len_val (select network__map
                                                      tla_local__4__1))
                             1)))
                   (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__1)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__2)
                                                true))
                                        (not (= tla_local__4__1
                                                tla_remote__5__2)))
                                   (= (select connstate__map tla_local__4__1) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar15| Int))
                                (= (ite (= 1 |#tvar15|) 1 0)
                                   (ite (and (<= 1 |#tvar15|)
                                             (<= |#tvar15|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__1))
                                                (- (+ |#tvar15| 1) 1))
                                        0))))
                         (= (select network__dom tla_local__4__1) true)))
                   (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__1)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__2)
                                                true))
                                        (not (= tla_local__4__1
                                                tla_remote__5__2)))
                                   (= (select connstate__map tla_local__4__1) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar14| Int))
                                (= (ite (= 1 |#tvar14|) 1 0)
                                   (ite (and (<= 1 |#tvar14|)
                                             (<= |#tvar14|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__1))
                                                (- (+ |#tvar14| 1) 1))
                                        0))))
                         (= (select network__dom tla_remote__5__2) true)))
                   (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__1) true))
                                   (and true
                                        (= (select Peers tla_remote__5__2) true))
                                   (not (= tla_local__4__1 tla_remote__5__2)))
                              (= (select connstate__map tla_local__4__1) 0))
                         (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                              (store ((as const
                                                                          (Array Int
                                                                                 Int))
                                                                       0)
                                                                     1
                                                                     1)))
                                 1)
                             (and (<= 1 1)
                                  (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                                   (store ((as const
                                                                               (Array Int
                                                                                      Int))
                                                                            0)
                                                                          1
                                                                          1)))
                                      (tla_sq1_len_val (select network__map
                                                               tla_local__4__1)))))))
                   (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__1) true))
                                   (and true
                                        (= (select Peers tla_remote__5__2) true))
                                   (not (= tla_local__4__1 tla_remote__5__2)))
                              (= (select connstate__map tla_local__4__1) 0))
                         (= (select network__dom tla_local__4__1) true)))
                   (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
                     (=> (and (and true (= (select Peers tla_local__4__1) true))
                              (and true
                                   (= (select Peers tla_remote__5__2) true))
                              (not (= tla_local__4__1 tla_remote__5__2)))
                         (= (select connstate__dom tla_local__4__1) true)))
                   (Inv Peers
                        tcb__dom
                        tcb__map
                        network__dom
                        network__map
                        connstate__dom
                        connstate__map)
                   (forall ((tla_local__4__1 Int) (tla_remote__5__2 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__1)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__2)
                                                true))
                                        (not (= tla_local__4__1
                                                tla_remote__5__2)))
                                   (= (select connstate__map tla_local__4__1) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar13| Int))
                                (= (ite (= 1 |#tvar13|) 1 0)
                                   (ite (and (<= 1 |#tvar13|)
                                             (<= |#tvar13|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__1))
                                                (- (+ |#tvar13| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__1)
                                   (store (ite (select network__dom
                                                       tla_remote__5__2)
                                               (store network__map
                                                      tla_remote__5__2
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__2))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__2))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__2))
                                                                            1)
                                                                         2)))
                                               network__map)
                                          tla_local__4__1
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__1))
                                                         1)
                                                      (lambda ((tla_i__4 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__4)
                                                                  (<= tla_i__4
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__1))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__1))
                                                                     (+ tla_i__4
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__2)
                                        (store network__map
                                               tla_remote__5__2
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__2))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__2))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__2))
                                                                     1)
                                                                  2)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__1)
                                   (store connstate__map tla_local__4__1 3)
                                   connstate__map))))
                   (forall ((tla_local__4__5 Int) (tla_remote__5__6 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__5)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__6)
                                                true))
                                        (not (= tla_local__4__5
                                                tla_remote__5__6)))
                                   (= (select connstate__map tla_local__4__5) 0))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              2)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                2)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar12| Int))
                                (= (ite (= 1 |#tvar12|) 2 0)
                                   (ite (and (<= 1 |#tvar12|)
                                             (<= |#tvar12|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              2)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                2)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__5))
                                                (- (+ |#tvar12| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__5)
                                   (store (ite (select network__dom
                                                       tla_remote__5__6)
                                               (store network__map
                                                      tla_remote__5__6
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__6))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__6))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__6))
                                                                            1)
                                                                         4)))
                                               network__map)
                                          tla_local__4__5
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__5))
                                                         1)
                                                      (lambda ((tla_i__8 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__8)
                                                                  (<= tla_i__8
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__5))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__5))
                                                                     (+ tla_i__8
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__6)
                                        (store network__map
                                               tla_remote__5__6
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__6))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__6))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__6))
                                                                     1)
                                                                  4)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__5)
                                   (store connstate__map tla_local__4__5 5)
                                   connstate__map))))
                   (forall ((tla_local__4__9 Int) (tla_remote__5__10 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__9)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__10)
                                                true))
                                        (not (= tla_local__4__9
                                                tla_remote__5__10)))
                                   (= (select connstate__map tla_local__4__9) 3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar11| Int))
                                (= (ite (= 1 |#tvar11|) 6 0)
                                   (ite (and (<= 1 |#tvar11|)
                                             (<= |#tvar11|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__9))
                                                (- (+ |#tvar11| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__9)
                                   (store network__map
                                          tla_local__4__9
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__9))
                                                         1)
                                                      (lambda ((tla_i__12 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__12)
                                                                  (<= tla_i__12
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__9))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__9))
                                                                     (+ tla_i__12
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__9)
                                   (store connstate__map tla_local__4__9 7)
                                   connstate__map))))
                   (forall ((tla_local__4__13 Int) (tla_remote__5__14 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__13)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__14)
                                                true))
                                        (not (= tla_local__4__13
                                                tla_remote__5__14)))
                                   (= (select connstate__map tla_local__4__13)
                                      3))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              4)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                4)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar10| Int))
                                (= (ite (= 1 |#tvar10|) 4 0)
                                   (ite (and (<= 1 |#tvar10|)
                                             (<= |#tvar10|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              4)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                4)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__13))
                                                (- (+ |#tvar10| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__13)
                                   (store network__map
                                          tla_local__4__13
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__13))
                                                         1)
                                                      (lambda ((tla_i__16 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__16)
                                                                  (<= tla_i__16
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__13))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__13))
                                                                     (+ tla_i__16
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__13)
                                   (store connstate__map tla_local__4__13 5)
                                   connstate__map))))
                   (forall ((tla_local__4__17 Int) (tla_remote__5__18 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__17)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__18)
                                                true))
                                        (not (= tla_local__4__17
                                                tla_remote__5__18)))
                                   (= (select connstate__map tla_local__4__17)
                                      7))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              1)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                1)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar9| Int))
                                (= (ite (= 1 |#tvar9|) 1 0)
                                   (ite (and (<= 1 |#tvar9|)
                                             (<= |#tvar9|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              1)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                1)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__17))
                                                (- (+ |#tvar9| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__17)
                                   (store (ite (select network__dom
                                                       tla_remote__5__18)
                                               (store network__map
                                                      tla_remote__5__18
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__18))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__18))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__18))
                                                                            1)
                                                                         2)))
                                               network__map)
                                          tla_local__4__17
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__17))
                                                         1)
                                                      (lambda ((tla_i__20 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__20)
                                                                  (<= tla_i__20
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__17))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__17))
                                                                     (+ tla_i__20
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__18)
                                        (store network__map
                                               tla_remote__5__18
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__18))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__18))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__18))
                                                                     1)
                                                                  2)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__17)
                                   (store connstate__map tla_local__4__17 3)
                                   connstate__map))))
                   (forall ((tla_local__4__21 Int) (tla_remote__5__22 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__21)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__22)
                                                true))
                                        (not (= tla_local__4__21
                                                tla_remote__5__22)))
                                   (= (select connstate__map tla_local__4__21)
                                      5))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar8| Int))
                                (= (ite (= 1 |#tvar8|) 8 0)
                                   (ite (and (<= 1 |#tvar8|)
                                             (<= |#tvar8|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__21))
                                                (- (+ |#tvar8| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__21)
                                   (store (ite (select network__dom
                                                       tla_remote__5__22)
                                               (store network__map
                                                      tla_remote__5__22
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__22))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__22))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__22))
                                                                            1)
                                                                         9)))
                                               network__map)
                                          tla_local__4__21
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__21))
                                                         1)
                                                      (lambda ((tla_i__24 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__24)
                                                                  (<= tla_i__24
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__21))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__21))
                                                                     (+ tla_i__24
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__22)
                                        (store network__map
                                               tla_remote__5__22
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__22))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__22))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__22))
                                                                     1)
                                                                  9)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__21)
                                   (store connstate__map tla_local__4__21 10)
                                   connstate__map))))
                   (forall ((tla_local__4__25 Int) (tla_remote__5__26 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__25)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__26)
                                                true))
                                        (not (= tla_local__4__25
                                                tla_remote__5__26)))
                                   (= (select connstate__map tla_local__4__25)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar7| Int))
                                (= (ite (= 1 |#tvar7|) 8 0)
                                   (ite (and (<= 1 |#tvar7|)
                                             (<= |#tvar7|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__25))
                                                (- (+ |#tvar7| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__25)
                                   (store (ite (select network__dom
                                                       tla_remote__5__26)
                                               (store network__map
                                                      tla_remote__5__26
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__26))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__26))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__26))
                                                                            1)
                                                                         9)))
                                               network__map)
                                          tla_local__4__25
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__25))
                                                         1)
                                                      (lambda ((tla_i__28 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__28)
                                                                  (<= tla_i__28
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__25))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__25))
                                                                     (+ tla_i__28
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__26)
                                        (store network__map
                                               tla_remote__5__26
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__26))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__26))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__26))
                                                                     1)
                                                                  9)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__25)
                                   (store connstate__map tla_local__4__25 12)
                                   connstate__map))))
                   (forall ((tla_local__4__29 Int) (tla_remote__5__30 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__29)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__30)
                                                true))
                                        (not (= tla_local__4__29
                                                tla_remote__5__30)))
                                   (= (select connstate__map tla_local__4__29)
                                      11))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar6| Int))
                                (= (ite (= 1 |#tvar6|) 9 0)
                                   (ite (and (<= 1 |#tvar6|)
                                             (<= |#tvar6|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__29))
                                                (- (+ |#tvar6| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__29)
                                   (store network__map
                                          tla_local__4__29
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__29))
                                                         1)
                                                      (lambda ((tla_i__32 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__32)
                                                                  (<= tla_i__32
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__29))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__29))
                                                                     (+ tla_i__32
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__29)
                                   (store connstate__map tla_local__4__29 13)
                                   connstate__map))))
                   (forall ((tla_local__4__33 Int) (tla_remote__5__34 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__33) true))
                                   (and true
                                        (= (select Peers tla_remote__5__34)
                                           true))
                                   (not (= tla_local__4__33 tla_remote__5__34)))
                              (= (select connstate__map tla_local__4__33) 13)
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              8)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                8)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar5| Int))
                                (= (ite (= 1 |#tvar5|) 8 0)
                                   (ite (and (<= 1 |#tvar5|)
                                             (<= |#tvar5|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              8)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                8)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__33))
                                                (- (+ |#tvar5| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__33)
                                   (store (ite (select network__dom
                                                       tla_remote__5__34)
                                               (store network__map
                                                      tla_remote__5__34
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__34))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__34))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__34))
                                                                            1)
                                                                         9)))
                                               network__map)
                                          tla_local__4__33
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__33))
                                                         1)
                                                      (lambda ((tla_i__36 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__36)
                                                                  (<= tla_i__36
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__33))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__33))
                                                                     (+ tla_i__36
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__34)
                                        (store network__map
                                               tla_remote__5__34
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__34))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__34))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__34))
                                                                     1)
                                                                  9)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__33)
                                   (store connstate__map tla_local__4__33 14)
                                   connstate__map))))
                   (forall ((tla_local__4__37 Int) (tla_remote__5__38 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__37) true))
                                   (and true
                                        (= (select Peers tla_remote__5__38)
                                           true))
                                   (not (= tla_local__4__37 tla_remote__5__38)))
                              (= (select connstate__map tla_local__4__37) 12)
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar4| Int))
                                (= (ite (= 1 |#tvar4|) 9 0)
                                   (ite (and (<= 1 |#tvar4|)
                                             (<= |#tvar4|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__37))
                                                (- (+ |#tvar4| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__37)
                                   (store network__map
                                          tla_local__4__37
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__37))
                                                         1)
                                                      (lambda ((tla_i__40 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__40)
                                                                  (<= tla_i__40
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__37))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__37))
                                                                     (+ tla_i__40
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__37)
                                   (store connstate__map tla_local__4__37 14)
                                   connstate__map))))
                   (forall ((tla_local__4__41 Int) (tla_remote__5__42 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__41) true))
                                   (and true
                                        (= (select Peers tla_remote__5__42)
                                           true))
                                   (not (= tla_local__4__41 tla_remote__5__42)))
                              (= (select connstate__map tla_local__4__41) 15)
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar3| Int))
                                (= (ite (= 1 |#tvar3|) 9 0)
                                   (ite (and (<= 1 |#tvar3|)
                                             (<= |#tvar3|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__41))
                                                (- (+ |#tvar3| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__41)
                                   (store network__map
                                          tla_local__4__41
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__4__41))
                                                         1)
                                                      (lambda ((tla_i__44 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__44)
                                                                  (<= tla_i__44
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__4__41))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__41))
                                                                     (+ tla_i__44
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__41)
                                   (store connstate__map tla_local__4__41 16)
                                   connstate__map))))
                   (forall ((tla_local__4__45 Int) (tla_remote__5__46 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__45) true))
                                   (and true
                                        (= (select Peers tla_remote__5__46)
                                           true))
                                   (not (= tla_local__4__45 tla_remote__5__46)))
                              (= (select connstate__map tla_local__4__45) 14)
                              (= (select tcb__map tla_local__4__45) true))
                         (Inv Peers
                              tcb__dom
                              (ite (select tcb__dom tla_local__4__45)
                                   (store tcb__map tla_local__4__45 false)
                                   tcb__map)
                              network__dom
                              network__map
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__45)
                                   (store connstate__map tla_local__4__45 16)
                                   connstate__map))))
                   (forall ((tla_local__4__47 Int) (tla_remote__5__48 Int))
                     (=> (and (and (and (and true
                                             (= (select Peers tla_local__4__47)
                                                true))
                                        (and true
                                             (= (select Peers tla_remote__5__48)
                                                true))
                                        (not (= tla_local__4__47
                                                tla_remote__5__48)))
                                   (= (select connstate__map tla_local__4__47)
                                      11))
                              (= 2
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                       (store (store ((as const
                                                                                          (Array Int
                                                                                                 Int))
                                                                                       0)
                                                                                     1
                                                                                     8)
                                                                              2
                                                                              9)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                         (store (store ((as const
                                                                                            (Array Int
                                                                                                   Int))
                                                                                         0)
                                                                                       1
                                                                                       8)
                                                                                2
                                                                                9)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar2| Int))
                                (= (ite (= 2 |#tvar2|)
                                        9
                                        (ite (= 1 |#tvar2|) 8 0))
                                   (ite (and (<= 1 |#tvar2|)
                                             (<= |#tvar2|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                                       (store (store ((as const
                                                                                                          (Array Int
                                                                                                                 Int))
                                                                                                       0)
                                                                                                     1
                                                                                                     8)
                                                                                              2
                                                                                              9)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                                         (store (store ((as const
                                                                                                            (Array Int
                                                                                                                   Int))
                                                                                                         0)
                                                                                                       1
                                                                                                       8)
                                                                                                2
                                                                                                9)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__4__47))
                                                (- (+ |#tvar2| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__4__47)
                                   (store (ite (select network__dom
                                                       tla_remote__5__48)
                                               (store network__map
                                                      tla_remote__5__48
                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__48))
                                                                     1)
                                                                  (store (tla_sq1_map_val (select network__map
                                                                                                  tla_remote__5__48))
                                                                         (+ (tla_sq1_len_val (select network__map
                                                                                                     tla_remote__5__48))
                                                                            1)
                                                                         9)))
                                               network__map)
                                          tla_local__4__47
                                          (tla_sq1_mk (ite (>= (tla_sq1_len_val (select network__map
                                                                                        tla_local__4__47))
                                                               3)
                                                           (+ (- (tla_sq1_len_val (select network__map
                                                                                          tla_local__4__47))
                                                                 3)
                                                              1)
                                                           0)
                                                      (lambda ((tla_i__50 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__50)
                                                                  (<= tla_i__50
                                                                      (ite (>= (tla_sq1_len_val (select network__map
                                                                                                        tla_local__4__47))
                                                                               3)
                                                                           (+ (- (tla_sq1_len_val (select network__map
                                                                                                          tla_local__4__47))
                                                                                 3)
                                                                              1)
                                                                           0)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__4__47))
                                                                     (- (+ tla_i__50
                                                                           3)
                                                                        1))
                                                             0))))
                                   (ite (select network__dom tla_remote__5__48)
                                        (store network__map
                                               tla_remote__5__48
                                               (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                       tla_remote__5__48))
                                                              1)
                                                           (store (tla_sq1_map_val (select network__map
                                                                                           tla_remote__5__48))
                                                                  (+ (tla_sq1_len_val (select network__map
                                                                                              tla_remote__5__48))
                                                                     1)
                                                                  9)))
                                        network__map))
                              connstate__dom
                              (ite (select connstate__dom tla_local__4__47)
                                   (store connstate__map tla_local__4__47 14)
                                   connstate__map))))
                   (forall ((tla_local__6__51 Int) (tla_remote__7__52 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__51) true))
                                   (and true
                                        (= (select Peers tla_remote__7__52)
                                           true))
                                   (not (= tla_local__6__51 tla_remote__7__52)))
                              (= (select tcb__map tla_local__6__51) true))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_remote__7__52)
                                   (store network__map
                                          tla_remote__7__52
                                          (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                  tla_remote__7__52))
                                                         1)
                                                      (store (tla_sq1_map_val (select network__map
                                                                                      tla_remote__7__52))
                                                             (+ (tla_sq1_len_val (select network__map
                                                                                         tla_remote__7__52))
                                                                1)
                                                             6)))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__6__51)
                                   (store connstate__map tla_local__6__51 14)
                                   connstate__map))))
                   (forall ((tla_local__6__53 Int) (tla_remote__7__54 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__53) true))
                                   (and true
                                        (= (select Peers tla_remote__7__54)
                                           true))
                                   (not (= tla_local__6__53 tla_remote__7__54)))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar1| Int))
                                (= (ite (= 1 |#tvar1|) 6 0)
                                   (ite (and (<= 1 |#tvar1|)
                                             (<= |#tvar1|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__6__53))
                                                (- (+ |#tvar1| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__6__53)
                                   (store network__map
                                          tla_local__6__53
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__6__53))
                                                         1)
                                                      (lambda ((tla_i__56 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__56)
                                                                  (<= tla_i__56
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__6__53))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__6__53))
                                                                     (+ tla_i__56
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__6__53)
                                   (store connstate__map tla_local__6__53 7)
                                   connstate__map))))
                   (forall ((tla_local__6__57 Int) (tla_remote__7__58 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__6__57) true))
                                   (and true
                                        (= (select Peers tla_remote__7__58)
                                           true))
                                   (not (= tla_local__6__57 tla_remote__7__58)))
                              (= 1
                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                       (store ((as const
                                                                                   (Array Int
                                                                                          Int))
                                                                                0)
                                                                              1
                                                                              6)))
                                          1)
                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                         (store ((as const
                                                                                     (Array Int
                                                                                            Int))
                                                                                  0)
                                                                                1
                                                                                6)))
                                            1)
                                         1)
                                      0))
                              (forall ((|#tvar0| Int))
                                (= (ite (= 1 |#tvar0|) 6 0)
                                   (ite (and (<= 1 |#tvar0|)
                                             (<= |#tvar0|
                                                 (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                                       (store ((as const
                                                                                                   (Array Int
                                                                                                          Int))
                                                                                                0)
                                                                                              1
                                                                                              6)))
                                                          1)
                                                      (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                                         (store ((as const
                                                                                                     (Array Int
                                                                                                            Int))
                                                                                                  0)
                                                                                                1
                                                                                                6)))
                                                            1)
                                                         1)
                                                      0)))
                                        (select (tla_sq1_map_val (select network__map
                                                                         tla_local__6__57))
                                                (- (+ |#tvar0| 1) 1))
                                        0))))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_local__6__57)
                                   (store network__map
                                          tla_local__6__57
                                          (tla_sq1_mk (- (tla_sq1_len_val (select network__map
                                                                                  tla_local__6__57))
                                                         1)
                                                      (lambda ((tla_i__60 Int))
                                                        (ite (and (<= 1
                                                                      tla_i__60)
                                                                  (<= tla_i__60
                                                                      (- (tla_sq1_len_val (select network__map
                                                                                                  tla_local__6__57))
                                                                         1)))
                                                             (select (tla_sq1_map_val (select network__map
                                                                                              tla_local__6__57))
                                                                     (+ tla_i__60
                                                                        1))
                                                             0))))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__6__57)
                                   (store connstate__map tla_local__6__57 16)
                                   connstate__map))))
                   (forall ((tla_local__8__61 Int) (tla_remote__9__62 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__61) true))
                                   (and true
                                        (= (select Peers tla_remote__9__62)
                                           true))
                                   (not (= tla_local__8__61 tla_remote__9__62)))
                              (= (select connstate__map tla_local__8__61) 16))
                         (Inv Peers
                              tcb__dom
                              (ite (select tcb__dom tla_local__8__61)
                                   (store tcb__map tla_local__8__61 true)
                                   tcb__map)
                              network__dom
                              (ite (select network__dom tla_remote__9__62)
                                   (store network__map
                                          tla_remote__9__62
                                          (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                  tla_remote__9__62))
                                                         1)
                                                      (store (tla_sq1_map_val (select network__map
                                                                                      tla_remote__9__62))
                                                             (+ (tla_sq1_len_val (select network__map
                                                                                         tla_remote__9__62))
                                                                1)
                                                             1)))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__61)
                                   (store connstate__map tla_local__8__61 0)
                                   connstate__map))))
                   (forall ((tla_local__8__63 Int) (tla_remote__9__64 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__63) true))
                                   (and true
                                        (= (select Peers tla_remote__9__64)
                                           true))
                                   (not (= tla_local__8__63 tla_remote__9__64)))
                              (= (select connstate__map tla_local__8__63) 16))
                         (Inv Peers
                              tcb__dom
                              (ite (select tcb__dom tla_local__8__63)
                                   (store tcb__map tla_local__8__63 true)
                                   tcb__map)
                              network__dom
                              network__map
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__63)
                                   (store connstate__map tla_local__8__63 7)
                                   connstate__map))))
                   (forall ((tla_local__8__65 Int) (tla_remote__9__66 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__65) true))
                                   (and true
                                        (= (select Peers tla_remote__9__66)
                                           true))
                                   (not (= tla_local__8__65 tla_remote__9__66)))
                              (= (select connstate__map tla_local__8__65) 0))
                         (Inv Peers
                              tcb__dom
                              (ite (select tcb__dom tla_local__8__65)
                                   (store tcb__map tla_local__8__65 false)
                                   tcb__map)
                              network__dom
                              network__map
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__65)
                                   (store connstate__map tla_local__8__65 16)
                                   connstate__map))))
                   (forall ((tla_local__8__67 Int) (tla_remote__9__68 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__67) true))
                                   (and true
                                        (= (select Peers tla_remote__9__68)
                                           true))
                                   (not (= tla_local__8__67 tla_remote__9__68)))
                              (= (select connstate__map tla_local__8__67) 3))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_remote__9__68)
                                   (store network__map
                                          tla_remote__9__68
                                          (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                  tla_remote__9__68))
                                                         1)
                                                      (store (tla_sq1_map_val (select network__map
                                                                                      tla_remote__9__68))
                                                             (+ (tla_sq1_len_val (select network__map
                                                                                         tla_remote__9__68))
                                                                1)
                                                             8)))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__67)
                                   (store connstate__map tla_local__8__67 11)
                                   connstate__map))))
                   (forall ((tla_local__8__69 Int) (tla_remote__9__70 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__69) true))
                                   (and true
                                        (= (select Peers tla_remote__9__70)
                                           true))
                                   (not (= tla_local__8__69 tla_remote__9__70)))
                              (= (select connstate__map tla_local__8__69) 7))
                         (Inv Peers
                              tcb__dom
                              (ite (select tcb__dom tla_local__8__69)
                                   (store tcb__map tla_local__8__69 false)
                                   tcb__map)
                              network__dom
                              network__map
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__69)
                                   (store connstate__map tla_local__8__69 16)
                                   connstate__map))))
                   (forall ((tla_local__8__71 Int) (tla_remote__9__72 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__71) true))
                                   (and true
                                        (= (select Peers tla_remote__9__72)
                                           true))
                                   (not (= tla_local__8__71 tla_remote__9__72)))
                              (= (select connstate__map tla_local__8__71) 5))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_remote__9__72)
                                   (store network__map
                                          tla_remote__9__72
                                          (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                  tla_remote__9__72))
                                                         1)
                                                      (store (tla_sq1_map_val (select network__map
                                                                                      tla_remote__9__72))
                                                             (+ (tla_sq1_len_val (select network__map
                                                                                         tla_remote__9__72))
                                                                1)
                                                             8)))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__71)
                                   (store connstate__map tla_local__8__71 11)
                                   connstate__map))))
                   (forall ((tla_local__8__73 Int) (tla_remote__9__74 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__73) true))
                                   (and true
                                        (= (select Peers tla_remote__9__74)
                                           true))
                                   (not (= tla_local__8__73 tla_remote__9__74)))
                              (= (select connstate__map tla_local__8__73) 10))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_remote__9__74)
                                   (store network__map
                                          tla_remote__9__74
                                          (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                  tla_remote__9__74))
                                                         1)
                                                      (store (tla_sq1_map_val (select network__map
                                                                                      tla_remote__9__74))
                                                             (+ (tla_sq1_len_val (select network__map
                                                                                         tla_remote__9__74))
                                                                1)
                                                             8)))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__73)
                                   (store connstate__map tla_local__8__73 15)
                                   connstate__map))))
                   (forall ((tla_local__8__75 Int) (tla_remote__9__76 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__8__75) true))
                                   (and true
                                        (= (select Peers tla_remote__9__76)
                                           true))
                                   (not (= tla_local__8__75 tla_remote__9__76)))
                              (= (select connstate__map tla_local__8__75) 7))
                         (Inv Peers
                              tcb__dom
                              tcb__map
                              network__dom
                              (ite (select network__dom tla_remote__9__76)
                                   (store network__map
                                          tla_remote__9__76
                                          (tla_sq1_mk (+ (tla_sq1_len_val (select network__map
                                                                                  tla_remote__9__76))
                                                         1)
                                                      (store (tla_sq1_map_val (select network__map
                                                                                      tla_remote__9__76))
                                                             (+ (tla_sq1_len_val (select network__map
                                                                                         tla_remote__9__76))
                                                                1)
                                                             1)))
                                   network__map)
                              connstate__dom
                              (ite (select connstate__dom tla_local__8__75)
                                   (store connstate__map tla_local__8__75 0)
                                   connstate__map))))))))))
(set-info :candidates (Inv ((Peers (Array Int Bool)) (tcb__dom (Array Int Bool)) (tcb__map (Array Int Bool)) (network__dom (Array Int Bool)) (network__map (Array Int |tla_sq1|)) (connstate__dom (Array Int Bool)) (connstate__map (Array Int Int))) ((forall ((tla_z__80 Int))
  (=> true
      (and (=> (= (select tcb__dom tla_z__80) true)
               (= (select Peers tla_z__80) true))
           (=> (= (select Peers tla_z__80) true)
               (= (select tcb__dom tla_z__80) true))))) (forall ((tla_z__80 Int))
  (=> (and true (= (select Peers tla_z__80) true)) true)) (forall ((tla_z__80 Int))
  (=> (not (= (select tcb__dom tla_z__80) true))
      (= (select tcb__map tla_z__80) false))) (forall ((tla_z__81 Int))
  (=> true
      (and (=> (= (select connstate__dom tla_z__81) true)
               (= (select Peers tla_z__81) true))
           (=> (= (select Peers tla_z__81) true)
               (= (select connstate__dom tla_z__81) true))))) (forall ((tla_z__81 Int))
  (=> (and true (= (select Peers tla_z__81) true))
      (or (= (select connstate__map tla_z__81) 7)
          (= (select connstate__map tla_z__81) 16)
          (= (select connstate__map tla_z__81) 0)
          (= (select connstate__map tla_z__81) 3)
          (= (select connstate__map tla_z__81) 5)
          (= (select connstate__map tla_z__81) 11)
          (= (select connstate__map tla_z__81) 13)
          (= (select connstate__map tla_z__81) 12)
          (= (select connstate__map tla_z__81) 10)
          (= (select connstate__map tla_z__81) 15)
          (= (select connstate__map tla_z__81) 14)))) (forall ((tla_z__81 Int))
  (=> (not (= (select connstate__dom tla_z__81) true))
      (= (select connstate__map tla_z__81) 0))) (forall ((tla_z__82 Int))
  (=> true
      (and (=> (= (select network__dom tla_z__82) true)
               (= (select Peers tla_z__82) true))
           (=> (= (select Peers tla_z__82) true)
               (= (select network__dom tla_z__82) true))))) (forall ((tla_z__82 Int))
  (=> (and true (= (select Peers tla_z__82) true))
      (forall ((tla_i__83 Int))
        (=> (and (<= 1 tla_i__83)
                 (<= tla_i__83
                     (tla_sq1_len_val (select network__map tla_z__82))))
            (or (= (select (tla_sq1_map_val (select network__map tla_z__82))
                           tla_i__83)
                   1)
                (= (select (tla_sq1_map_val (select network__map tla_z__82))
                           tla_i__83)
                   2)
                (= (select (tla_sq1_map_val (select network__map tla_z__82))
                           tla_i__83)
                   4)
                (= (select (tla_sq1_map_val (select network__map tla_z__82))
                           tla_i__83)
                   6)
                (= (select (tla_sq1_map_val (select network__map tla_z__82))
                           tla_i__83)
                   8)
                (= (select (tla_sq1_map_val (select network__map tla_z__82))
                           tla_i__83)
                   9)))))) (forall ((tla_z__82 Int))
  (=> (not (= (select network__dom tla_z__82) true))
      (= (select network__map tla_z__82)
         (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))) (forall ((tla_local__84 Int))
  (=> (and true
           (= (select Peers tla_local__84) true)
           (= (select network__map tla_local__84)
              (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
      (forall ((tla_remote__85 Int))
        (=> (and true
                 (= (select Peers tla_remote__85) true)
                 (= (select network__map tla_remote__85)
                    (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
            (and (=> (= (select connstate__map tla_local__84) 5)
                     (= (select connstate__map tla_remote__85) 5))
                 (=> (= (select connstate__map tla_remote__85) 5)
                     (= (select connstate__map tla_local__84) 5))))))) (forall ((tla_remote__137 Int) (tla_local__136 Int))
  (=> (and true
           (= (select Peers tla_local__136) true)
           true
           (= (select Peers tla_remote__137) true)
           (not (= tla_local__136 tla_remote__137)))
      (= (select connstate__dom tla_local__136) true))) (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
  (=> (and true
           (= (select Peers tla_local__10__132) true)
           true
           (= (select Peers tla_remote__11__133) true)
           (not (= tla_local__10__132 tla_remote__11__133))
           (= (select connstate__map tla_local__10__132) 11)
           (= 2
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                    (store (store ((as const
                                                                       (Array Int
                                                                              Int))
                                                                    0)
                                                                  1
                                                                  8)
                                                           2
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                      (store (store ((as const
                                                                         (Array Int
                                                                                Int))
                                                                      0)
                                                                    1
                                                                    8)
                                                             2
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar82| Int))
             (= (ite (= 2 |#tvar82|) 9 (ite (= 1 |#tvar82|) 8 0))
                (ite (and (<= 1 |#tvar82|)
                          (<= |#tvar82|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                    (store (store ((as const
                                                                                       (Array Int
                                                                                              Int))
                                                                                    0)
                                                                                  1
                                                                                  8)
                                                                           2
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                      (store (store ((as const
                                                                                         (Array Int
                                                                                                Int))
                                                                                      0)
                                                                                    1
                                                                                    8)
                                                                             2
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__132))
                             (- (+ |#tvar82| 1) 1))
                     0))))
      (=> (>= (tla_sq1_len_val (select network__map tla_local__10__132)) 3)
          (and (<= 1 3)
               (<= (tla_sq1_len_val (select network__map tla_local__10__132))
                   (tla_sq1_len_val (select network__map tla_local__10__132))))))) (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
  (=> (and true
           (= (select Peers tla_local__10__132) true)
           true
           (= (select Peers tla_remote__11__133) true)
           (not (= tla_local__10__132 tla_remote__11__133))
           (= (select connstate__map tla_local__10__132) 11)
           (= 2
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                    (store (store ((as const
                                                                       (Array Int
                                                                              Int))
                                                                    0)
                                                                  1
                                                                  8)
                                                           2
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                      (store (store ((as const
                                                                         (Array Int
                                                                                Int))
                                                                      0)
                                                                    1
                                                                    8)
                                                             2
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar83| Int))
             (= (ite (= 2 |#tvar83|) 9 (ite (= 1 |#tvar83|) 8 0))
                (ite (and (<= 1 |#tvar83|)
                          (<= |#tvar83|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                    (store (store ((as const
                                                                                       (Array Int
                                                                                              Int))
                                                                                    0)
                                                                                  1
                                                                                  8)
                                                                           2
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                      (store (store ((as const
                                                                                         (Array Int
                                                                                                Int))
                                                                                      0)
                                                                                    1
                                                                                    8)
                                                                             2
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__132))
                             (- (+ |#tvar83| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__132) true))) (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
  (=> (and true
           (= (select Peers tla_local__10__132) true)
           true
           (= (select Peers tla_remote__11__133) true)
           (not (= tla_local__10__132 tla_remote__11__133))
           (= (select connstate__map tla_local__10__132) 11)
           (= 2
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                    (store (store ((as const
                                                                       (Array Int
                                                                              Int))
                                                                    0)
                                                                  1
                                                                  8)
                                                           2
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                      (store (store ((as const
                                                                         (Array Int
                                                                                Int))
                                                                      0)
                                                                    1
                                                                    8)
                                                             2
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar84| Int))
             (= (ite (= 2 |#tvar84|) 9 (ite (= 1 |#tvar84|) 8 0))
                (ite (and (<= 1 |#tvar84|)
                          (<= |#tvar84|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                    (store (store ((as const
                                                                                       (Array Int
                                                                                              Int))
                                                                                    0)
                                                                                  1
                                                                                  8)
                                                                           2
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                      (store (store ((as const
                                                                                         (Array Int
                                                                                                Int))
                                                                                      0)
                                                                                    1
                                                                                    8)
                                                                             2
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__132))
                             (- (+ |#tvar84| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__133) true))) (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
  (=> (and true
           (= (select Peers tla_local__10__132) true)
           true
           (= (select Peers tla_remote__11__133) true)
           (not (= tla_local__10__132 tla_remote__11__133))
           (= (select connstate__map tla_local__10__132) 11))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 2
                                           (store (store ((as const
                                                              (Array Int Int))
                                                           0)
                                                         1
                                                         8)
                                                  2
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 2
                                                (store (store ((as const
                                                                   (Array Int
                                                                          Int))
                                                                0)
                                                              1
                                                              8)
                                                       2
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__10__132))))))) (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
  (=> (and true
           (= (select Peers tla_local__10__132) true)
           true
           (= (select Peers tla_remote__11__133) true)
           (not (= tla_local__10__132 tla_remote__11__133))
           (= (select connstate__map tla_local__10__132) 11))
      (= (select network__dom tla_local__10__132) true))) (forall ((tla_remote__11__133 Int) (tla_local__10__132 Int))
  (=> (and true
           (= (select Peers tla_local__10__132) true)
           true
           (= (select Peers tla_remote__11__133) true)
           (not (= tla_local__10__132 tla_remote__11__133)))
      (= (select connstate__dom tla_local__10__132) true))) (forall ((tla_remote__11__131 Int) (tla_local__10__130 Int))
  (=> (and true
           (= (select Peers tla_local__10__130) true)
           true
           (= (select Peers tla_remote__11__131) true)
           (not (= tla_local__10__130 tla_remote__11__131))
           (= (select connstate__map tla_local__10__130) 14))
      (= (select tcb__dom tla_local__10__130) true))) (forall ((tla_remote__11__131 Int) (tla_local__10__130 Int))
  (=> (and true
           (= (select Peers tla_local__10__130) true)
           true
           (= (select Peers tla_remote__11__131) true)
           (not (= tla_local__10__130 tla_remote__11__131)))
      (= (select connstate__dom tla_local__10__130) true))) (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
  (=> (and true
           (= (select Peers tla_local__10__126) true)
           true
           (= (select Peers tla_remote__11__127) true)
           (not (= tla_local__10__126 tla_remote__11__127))
           (= (select connstate__map tla_local__10__126) 15)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar85| Int))
             (= (ite (= 1 |#tvar85|) 9 0)
                (ite (and (<= 1 |#tvar85|)
                          (<= |#tvar85|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__126))
                             (- (+ |#tvar85| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__126)) 1))) (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
  (=> (and true
           (= (select Peers tla_local__10__126) true)
           true
           (= (select Peers tla_remote__11__127) true)
           (not (= tla_local__10__126 tla_remote__11__127))
           (= (select connstate__map tla_local__10__126) 15)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar86| Int))
             (= (ite (= 1 |#tvar86|) 9 0)
                (ite (and (<= 1 |#tvar86|)
                          (<= |#tvar86|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__126))
                             (- (+ |#tvar86| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__126) true))) (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
  (=> (and true
           (= (select Peers tla_local__10__126) true)
           true
           (= (select Peers tla_remote__11__127) true)
           (not (= tla_local__10__126 tla_remote__11__127))
           (= (select connstate__map tla_local__10__126) 15))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__10__126))))))) (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
  (=> (and true
           (= (select Peers tla_local__10__126) true)
           true
           (= (select Peers tla_remote__11__127) true)
           (not (= tla_local__10__126 tla_remote__11__127))
           (= (select connstate__map tla_local__10__126) 15))
      (= (select network__dom tla_local__10__126) true))) (forall ((tla_remote__11__127 Int) (tla_local__10__126 Int))
  (=> (and true
           (= (select Peers tla_local__10__126) true)
           true
           (= (select Peers tla_remote__11__127) true)
           (not (= tla_local__10__126 tla_remote__11__127)))
      (= (select connstate__dom tla_local__10__126) true))) (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
  (=> (and true
           (= (select Peers tla_local__10__122) true)
           true
           (= (select Peers tla_remote__11__123) true)
           (not (= tla_local__10__122 tla_remote__11__123))
           (= (select connstate__map tla_local__10__122) 12)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar87| Int))
             (= (ite (= 1 |#tvar87|) 9 0)
                (ite (and (<= 1 |#tvar87|)
                          (<= |#tvar87|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__122))
                             (- (+ |#tvar87| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__122)) 1))) (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
  (=> (and true
           (= (select Peers tla_local__10__122) true)
           true
           (= (select Peers tla_remote__11__123) true)
           (not (= tla_local__10__122 tla_remote__11__123))
           (= (select connstate__map tla_local__10__122) 12)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar88| Int))
             (= (ite (= 1 |#tvar88|) 9 0)
                (ite (and (<= 1 |#tvar88|)
                          (<= |#tvar88|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__122))
                             (- (+ |#tvar88| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__122) true))) (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
  (=> (and true
           (= (select Peers tla_local__10__122) true)
           true
           (= (select Peers tla_remote__11__123) true)
           (not (= tla_local__10__122 tla_remote__11__123))
           (= (select connstate__map tla_local__10__122) 12))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__10__122))))))) (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
  (=> (and true
           (= (select Peers tla_local__10__122) true)
           true
           (= (select Peers tla_remote__11__123) true)
           (not (= tla_local__10__122 tla_remote__11__123))
           (= (select connstate__map tla_local__10__122) 12))
      (= (select network__dom tla_local__10__122) true))) (forall ((tla_remote__11__123 Int) (tla_local__10__122 Int))
  (=> (and true
           (= (select Peers tla_local__10__122) true)
           true
           (= (select Peers tla_remote__11__123) true)
           (not (= tla_local__10__122 tla_remote__11__123)))
      (= (select connstate__dom tla_local__10__122) true))) (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
  (=> (and true
           (= (select Peers tla_local__10__118) true)
           true
           (= (select Peers tla_remote__11__119) true)
           (not (= tla_local__10__118 tla_remote__11__119))
           (= (select connstate__map tla_local__10__118) 13)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar89| Int))
             (= (ite (= 1 |#tvar89|) 8 0)
                (ite (and (<= 1 |#tvar89|)
                          (<= |#tvar89|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__118))
                             (- (+ |#tvar89| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__118)) 1))) (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
  (=> (and true
           (= (select Peers tla_local__10__118) true)
           true
           (= (select Peers tla_remote__11__119) true)
           (not (= tla_local__10__118 tla_remote__11__119))
           (= (select connstate__map tla_local__10__118) 13)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar90| Int))
             (= (ite (= 1 |#tvar90|) 8 0)
                (ite (and (<= 1 |#tvar90|)
                          (<= |#tvar90|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__118))
                             (- (+ |#tvar90| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__118) true))) (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
  (=> (and true
           (= (select Peers tla_local__10__118) true)
           true
           (= (select Peers tla_remote__11__119) true)
           (not (= tla_local__10__118 tla_remote__11__119))
           (= (select connstate__map tla_local__10__118) 13)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar91| Int))
             (= (ite (= 1 |#tvar91|) 8 0)
                (ite (and (<= 1 |#tvar91|)
                          (<= |#tvar91|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__118))
                             (- (+ |#tvar91| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__119) true))) (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
  (=> (and true
           (= (select Peers tla_local__10__118) true)
           true
           (= (select Peers tla_remote__11__119) true)
           (not (= tla_local__10__118 tla_remote__11__119))
           (= (select connstate__map tla_local__10__118) 13))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  8)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       8)))
                   (tla_sq1_len_val (select network__map tla_local__10__118))))))) (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
  (=> (and true
           (= (select Peers tla_local__10__118) true)
           true
           (= (select Peers tla_remote__11__119) true)
           (not (= tla_local__10__118 tla_remote__11__119))
           (= (select connstate__map tla_local__10__118) 13))
      (= (select network__dom tla_local__10__118) true))) (forall ((tla_remote__11__119 Int) (tla_local__10__118 Int))
  (=> (and true
           (= (select Peers tla_local__10__118) true)
           true
           (= (select Peers tla_remote__11__119) true)
           (not (= tla_local__10__118 tla_remote__11__119)))
      (= (select connstate__dom tla_local__10__118) true))) (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
  (=> (and true
           (= (select Peers tla_local__10__114) true)
           true
           (= (select Peers tla_remote__11__115) true)
           (not (= tla_local__10__114 tla_remote__11__115))
           (= (select connstate__map tla_local__10__114) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar92| Int))
             (= (ite (= 1 |#tvar92|) 9 0)
                (ite (and (<= 1 |#tvar92|)
                          (<= |#tvar92|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__114))
                             (- (+ |#tvar92| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__114)) 1))) (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
  (=> (and true
           (= (select Peers tla_local__10__114) true)
           true
           (= (select Peers tla_remote__11__115) true)
           (not (= tla_local__10__114 tla_remote__11__115))
           (= (select connstate__map tla_local__10__114) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar93| Int))
             (= (ite (= 1 |#tvar93|) 9 0)
                (ite (and (<= 1 |#tvar93|)
                          (<= |#tvar93|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__114))
                             (- (+ |#tvar93| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__114) true))) (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
  (=> (and true
           (= (select Peers tla_local__10__114) true)
           true
           (= (select Peers tla_remote__11__115) true)
           (not (= tla_local__10__114 tla_remote__11__115))
           (= (select connstate__map tla_local__10__114) 11))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__10__114))))))) (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
  (=> (and true
           (= (select Peers tla_local__10__114) true)
           true
           (= (select Peers tla_remote__11__115) true)
           (not (= tla_local__10__114 tla_remote__11__115))
           (= (select connstate__map tla_local__10__114) 11))
      (= (select network__dom tla_local__10__114) true))) (forall ((tla_remote__11__115 Int) (tla_local__10__114 Int))
  (=> (and true
           (= (select Peers tla_local__10__114) true)
           true
           (= (select Peers tla_remote__11__115) true)
           (not (= tla_local__10__114 tla_remote__11__115)))
      (= (select connstate__dom tla_local__10__114) true))) (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
  (=> (and true
           (= (select Peers tla_local__10__110) true)
           true
           (= (select Peers tla_remote__11__111) true)
           (not (= tla_local__10__110 tla_remote__11__111))
           (= (select connstate__map tla_local__10__110) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar94| Int))
             (= (ite (= 1 |#tvar94|) 8 0)
                (ite (and (<= 1 |#tvar94|)
                          (<= |#tvar94|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__110))
                             (- (+ |#tvar94| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__110)) 1))) (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
  (=> (and true
           (= (select Peers tla_local__10__110) true)
           true
           (= (select Peers tla_remote__11__111) true)
           (not (= tla_local__10__110 tla_remote__11__111))
           (= (select connstate__map tla_local__10__110) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar95| Int))
             (= (ite (= 1 |#tvar95|) 8 0)
                (ite (and (<= 1 |#tvar95|)
                          (<= |#tvar95|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__110))
                             (- (+ |#tvar95| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__110) true))) (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
  (=> (and true
           (= (select Peers tla_local__10__110) true)
           true
           (= (select Peers tla_remote__11__111) true)
           (not (= tla_local__10__110 tla_remote__11__111))
           (= (select connstate__map tla_local__10__110) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar96| Int))
             (= (ite (= 1 |#tvar96|) 8 0)
                (ite (and (<= 1 |#tvar96|)
                          (<= |#tvar96|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__110))
                             (- (+ |#tvar96| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__111) true))) (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
  (=> (and true
           (= (select Peers tla_local__10__110) true)
           true
           (= (select Peers tla_remote__11__111) true)
           (not (= tla_local__10__110 tla_remote__11__111))
           (= (select connstate__map tla_local__10__110) 11))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  8)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       8)))
                   (tla_sq1_len_val (select network__map tla_local__10__110))))))) (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
  (=> (and true
           (= (select Peers tla_local__10__110) true)
           true
           (= (select Peers tla_remote__11__111) true)
           (not (= tla_local__10__110 tla_remote__11__111))
           (= (select connstate__map tla_local__10__110) 11))
      (= (select network__dom tla_local__10__110) true))) (forall ((tla_remote__11__111 Int) (tla_local__10__110 Int))
  (=> (and true
           (= (select Peers tla_local__10__110) true)
           true
           (= (select Peers tla_remote__11__111) true)
           (not (= tla_local__10__110 tla_remote__11__111)))
      (= (select connstate__dom tla_local__10__110) true))) (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
  (=> (and true
           (= (select Peers tla_local__10__106) true)
           true
           (= (select Peers tla_remote__11__107) true)
           (not (= tla_local__10__106 tla_remote__11__107))
           (= (select connstate__map tla_local__10__106) 5)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar97| Int))
             (= (ite (= 1 |#tvar97|) 8 0)
                (ite (and (<= 1 |#tvar97|)
                          (<= |#tvar97|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__106))
                             (- (+ |#tvar97| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__106)) 1))) (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
  (=> (and true
           (= (select Peers tla_local__10__106) true)
           true
           (= (select Peers tla_remote__11__107) true)
           (not (= tla_local__10__106 tla_remote__11__107))
           (= (select connstate__map tla_local__10__106) 5)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar98| Int))
             (= (ite (= 1 |#tvar98|) 8 0)
                (ite (and (<= 1 |#tvar98|)
                          (<= |#tvar98|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__106))
                             (- (+ |#tvar98| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__106) true))) (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
  (=> (and true
           (= (select Peers tla_local__10__106) true)
           true
           (= (select Peers tla_remote__11__107) true)
           (not (= tla_local__10__106 tla_remote__11__107))
           (= (select connstate__map tla_local__10__106) 5)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar99| Int))
             (= (ite (= 1 |#tvar99|) 8 0)
                (ite (and (<= 1 |#tvar99|)
                          (<= |#tvar99|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__106))
                             (- (+ |#tvar99| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__107) true))) (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
  (=> (and true
           (= (select Peers tla_local__10__106) true)
           true
           (= (select Peers tla_remote__11__107) true)
           (not (= tla_local__10__106 tla_remote__11__107))
           (= (select connstate__map tla_local__10__106) 5))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  8)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       8)))
                   (tla_sq1_len_val (select network__map tla_local__10__106))))))) (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
  (=> (and true
           (= (select Peers tla_local__10__106) true)
           true
           (= (select Peers tla_remote__11__107) true)
           (not (= tla_local__10__106 tla_remote__11__107))
           (= (select connstate__map tla_local__10__106) 5))
      (= (select network__dom tla_local__10__106) true))) (forall ((tla_remote__11__107 Int) (tla_local__10__106 Int))
  (=> (and true
           (= (select Peers tla_local__10__106) true)
           true
           (= (select Peers tla_remote__11__107) true)
           (not (= tla_local__10__106 tla_remote__11__107)))
      (= (select connstate__dom tla_local__10__106) true))) (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
  (=> (and true
           (= (select Peers tla_local__10__102) true)
           true
           (= (select Peers tla_remote__11__103) true)
           (not (= tla_local__10__102 tla_remote__11__103))
           (= (select connstate__map tla_local__10__102) 7)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar100| Int))
             (= (ite (= 1 |#tvar100|) 1 0)
                (ite (and (<= 1 |#tvar100|)
                          (<= |#tvar100|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__102))
                             (- (+ |#tvar100| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__102)) 1))) (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
  (=> (and true
           (= (select Peers tla_local__10__102) true)
           true
           (= (select Peers tla_remote__11__103) true)
           (not (= tla_local__10__102 tla_remote__11__103))
           (= (select connstate__map tla_local__10__102) 7)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar101| Int))
             (= (ite (= 1 |#tvar101|) 1 0)
                (ite (and (<= 1 |#tvar101|)
                          (<= |#tvar101|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__102))
                             (- (+ |#tvar101| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__102) true))) (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
  (=> (and true
           (= (select Peers tla_local__10__102) true)
           true
           (= (select Peers tla_remote__11__103) true)
           (not (= tla_local__10__102 tla_remote__11__103))
           (= (select connstate__map tla_local__10__102) 7)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar102| Int))
             (= (ite (= 1 |#tvar102|) 1 0)
                (ite (and (<= 1 |#tvar102|)
                          (<= |#tvar102|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__102))
                             (- (+ |#tvar102| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__103) true))) (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
  (=> (and true
           (= (select Peers tla_local__10__102) true)
           true
           (= (select Peers tla_remote__11__103) true)
           (not (= tla_local__10__102 tla_remote__11__103))
           (= (select connstate__map tla_local__10__102) 7))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  1)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       1)))
                   (tla_sq1_len_val (select network__map tla_local__10__102))))))) (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
  (=> (and true
           (= (select Peers tla_local__10__102) true)
           true
           (= (select Peers tla_remote__11__103) true)
           (not (= tla_local__10__102 tla_remote__11__103))
           (= (select connstate__map tla_local__10__102) 7))
      (= (select network__dom tla_local__10__102) true))) (forall ((tla_remote__11__103 Int) (tla_local__10__102 Int))
  (=> (and true
           (= (select Peers tla_local__10__102) true)
           true
           (= (select Peers tla_remote__11__103) true)
           (not (= tla_local__10__102 tla_remote__11__103)))
      (= (select connstate__dom tla_local__10__102) true))) (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
  (=> (and true
           (= (select Peers tla_local__10__98) true)
           true
           (= (select Peers tla_remote__11__99) true)
           (not (= tla_local__10__98 tla_remote__11__99))
           (= (select connstate__map tla_local__10__98) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           4)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             4)))
                         1)
                      1)
                   0))
           (forall ((|#tvar103| Int))
             (= (ite (= 1 |#tvar103|) 4 0)
                (ite (and (<= 1 |#tvar103|)
                          (<= |#tvar103|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           4)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             4)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__98))
                             (- (+ |#tvar103| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__98)) 1))) (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
  (=> (and true
           (= (select Peers tla_local__10__98) true)
           true
           (= (select Peers tla_remote__11__99) true)
           (not (= tla_local__10__98 tla_remote__11__99))
           (= (select connstate__map tla_local__10__98) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           4)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             4)))
                         1)
                      1)
                   0))
           (forall ((|#tvar104| Int))
             (= (ite (= 1 |#tvar104|) 4 0)
                (ite (and (<= 1 |#tvar104|)
                          (<= |#tvar104|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           4)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             4)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__98))
                             (- (+ |#tvar104| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__98) true))) (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
  (=> (and true
           (= (select Peers tla_local__10__98) true)
           true
           (= (select Peers tla_remote__11__99) true)
           (not (= tla_local__10__98 tla_remote__11__99))
           (= (select connstate__map tla_local__10__98) 3))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  4)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       4)))
                   (tla_sq1_len_val (select network__map tla_local__10__98))))))) (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
  (=> (and true
           (= (select Peers tla_local__10__98) true)
           true
           (= (select Peers tla_remote__11__99) true)
           (not (= tla_local__10__98 tla_remote__11__99))
           (= (select connstate__map tla_local__10__98) 3))
      (= (select network__dom tla_local__10__98) true))) (forall ((tla_remote__11__99 Int) (tla_local__10__98 Int))
  (=> (and true
           (= (select Peers tla_local__10__98) true)
           true
           (= (select Peers tla_remote__11__99) true)
           (not (= tla_local__10__98 tla_remote__11__99)))
      (= (select connstate__dom tla_local__10__98) true))) (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
  (=> (and true
           (= (select Peers tla_local__10__94) true)
           true
           (= (select Peers tla_remote__11__95) true)
           (not (= tla_local__10__94 tla_remote__11__95))
           (= (select connstate__map tla_local__10__94) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar105| Int))
             (= (ite (= 1 |#tvar105|) 6 0)
                (ite (and (<= 1 |#tvar105|)
                          (<= |#tvar105|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__94))
                             (- (+ |#tvar105| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__94)) 1))) (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
  (=> (and true
           (= (select Peers tla_local__10__94) true)
           true
           (= (select Peers tla_remote__11__95) true)
           (not (= tla_local__10__94 tla_remote__11__95))
           (= (select connstate__map tla_local__10__94) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar106| Int))
             (= (ite (= 1 |#tvar106|) 6 0)
                (ite (and (<= 1 |#tvar106|)
                          (<= |#tvar106|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__94))
                             (- (+ |#tvar106| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__94) true))) (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
  (=> (and true
           (= (select Peers tla_local__10__94) true)
           true
           (= (select Peers tla_remote__11__95) true)
           (not (= tla_local__10__94 tla_remote__11__95))
           (= (select connstate__map tla_local__10__94) 3))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  6)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       6)))
                   (tla_sq1_len_val (select network__map tla_local__10__94))))))) (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
  (=> (and true
           (= (select Peers tla_local__10__94) true)
           true
           (= (select Peers tla_remote__11__95) true)
           (not (= tla_local__10__94 tla_remote__11__95))
           (= (select connstate__map tla_local__10__94) 3))
      (= (select network__dom tla_local__10__94) true))) (forall ((tla_remote__11__95 Int) (tla_local__10__94 Int))
  (=> (and true
           (= (select Peers tla_local__10__94) true)
           true
           (= (select Peers tla_remote__11__95) true)
           (not (= tla_local__10__94 tla_remote__11__95)))
      (= (select connstate__dom tla_local__10__94) true))) (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
  (=> (and true
           (= (select Peers tla_local__10__90) true)
           true
           (= (select Peers tla_remote__11__91) true)
           (not (= tla_local__10__90 tla_remote__11__91))
           (= (select connstate__map tla_local__10__90) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           2)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             2)))
                         1)
                      1)
                   0))
           (forall ((|#tvar107| Int))
             (= (ite (= 1 |#tvar107|) 2 0)
                (ite (and (<= 1 |#tvar107|)
                          (<= |#tvar107|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           2)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             2)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__90))
                             (- (+ |#tvar107| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__90)) 1))) (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
  (=> (and true
           (= (select Peers tla_local__10__90) true)
           true
           (= (select Peers tla_remote__11__91) true)
           (not (= tla_local__10__90 tla_remote__11__91))
           (= (select connstate__map tla_local__10__90) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           2)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             2)))
                         1)
                      1)
                   0))
           (forall ((|#tvar108| Int))
             (= (ite (= 1 |#tvar108|) 2 0)
                (ite (and (<= 1 |#tvar108|)
                          (<= |#tvar108|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           2)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             2)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__90))
                             (- (+ |#tvar108| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__90) true))) (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
  (=> (and true
           (= (select Peers tla_local__10__90) true)
           true
           (= (select Peers tla_remote__11__91) true)
           (not (= tla_local__10__90 tla_remote__11__91))
           (= (select connstate__map tla_local__10__90) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           2)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             2)))
                         1)
                      1)
                   0))
           (forall ((|#tvar109| Int))
             (= (ite (= 1 |#tvar109|) 2 0)
                (ite (and (<= 1 |#tvar109|)
                          (<= |#tvar109|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           2)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             2)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__90))
                             (- (+ |#tvar109| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__91) true))) (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
  (=> (and true
           (= (select Peers tla_local__10__90) true)
           true
           (= (select Peers tla_remote__11__91) true)
           (not (= tla_local__10__90 tla_remote__11__91))
           (= (select connstate__map tla_local__10__90) 0))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  2)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       2)))
                   (tla_sq1_len_val (select network__map tla_local__10__90))))))) (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
  (=> (and true
           (= (select Peers tla_local__10__90) true)
           true
           (= (select Peers tla_remote__11__91) true)
           (not (= tla_local__10__90 tla_remote__11__91))
           (= (select connstate__map tla_local__10__90) 0))
      (= (select network__dom tla_local__10__90) true))) (forall ((tla_remote__11__91 Int) (tla_local__10__90 Int))
  (=> (and true
           (= (select Peers tla_local__10__90) true)
           true
           (= (select Peers tla_remote__11__91) true)
           (not (= tla_local__10__90 tla_remote__11__91)))
      (= (select connstate__dom tla_local__10__90) true))) (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
  (=> (and true
           (= (select Peers tla_local__10__86) true)
           true
           (= (select Peers tla_remote__11__87) true)
           (not (= tla_local__10__86 tla_remote__11__87))
           (= (select connstate__map tla_local__10__86) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar110| Int))
             (= (ite (= 1 |#tvar110|) 1 0)
                (ite (and (<= 1 |#tvar110|)
                          (<= |#tvar110|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__86))
                             (- (+ |#tvar110| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__10__86)) 1))) (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
  (=> (and true
           (= (select Peers tla_local__10__86) true)
           true
           (= (select Peers tla_remote__11__87) true)
           (not (= tla_local__10__86 tla_remote__11__87))
           (= (select connstate__map tla_local__10__86) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar111| Int))
             (= (ite (= 1 |#tvar111|) 1 0)
                (ite (and (<= 1 |#tvar111|)
                          (<= |#tvar111|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__86))
                             (- (+ |#tvar111| 1) 1))
                     0))))
      (= (select network__dom tla_local__10__86) true))) (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
  (=> (and true
           (= (select Peers tla_local__10__86) true)
           true
           (= (select Peers tla_remote__11__87) true)
           (not (= tla_local__10__86 tla_remote__11__87))
           (= (select connstate__map tla_local__10__86) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar112| Int))
             (= (ite (= 1 |#tvar112|) 1 0)
                (ite (and (<= 1 |#tvar112|)
                          (<= |#tvar112|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__10__86))
                             (- (+ |#tvar112| 1) 1))
                     0))))
      (= (select network__dom tla_remote__11__87) true))) (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
  (=> (and true
           (= (select Peers tla_local__10__86) true)
           true
           (= (select Peers tla_remote__11__87) true)
           (not (= tla_local__10__86 tla_remote__11__87))
           (= (select connstate__map tla_local__10__86) 0))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  1)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       1)))
                   (tla_sq1_len_val (select network__map tla_local__10__86))))))) (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
  (=> (and true
           (= (select Peers tla_local__10__86) true)
           true
           (= (select Peers tla_remote__11__87) true)
           (not (= tla_local__10__86 tla_remote__11__87))
           (= (select connstate__map tla_local__10__86) 0))
      (= (select network__dom tla_local__10__86) true))) (forall ((tla_remote__11__87 Int) (tla_local__10__86 Int))
  (=> (and true
           (= (select Peers tla_local__10__86) true)
           true
           (= (select Peers tla_remote__11__87) true)
           (not (= tla_local__10__86 tla_remote__11__87)))
      (= (select connstate__dom tla_local__10__86) true))) (forall ((tla_remote__85 Int) (tla_local__84 Int))
  (=> (and true
           (= (select Peers tla_local__84) true)
           (= (select network__map tla_local__84)
              (tla_sq1_mk 0 ((as const (Array Int Int)) 0)))
           true
           (= (select Peers tla_remote__85) true)
           (= (select network__map tla_remote__85)
              (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
      (= (select connstate__dom tla_local__84) true))) (forall ((tla_remote__85 Int) (tla_local__84 Int))
  (=> (and true
           (= (select Peers tla_local__84) true)
           (= (select network__map tla_local__84)
              (tla_sq1_mk 0 ((as const (Array Int Int)) 0)))
           true
           (= (select Peers tla_remote__85) true)
           (= (select network__map tla_remote__85)
              (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
      (= (select connstate__dom tla_remote__85) true))) (forall ((tla_remote__85 Int) (tla_local__84 Int))
  (=> (and true
           (= (select Peers tla_local__84) true)
           (= (select network__map tla_local__84)
              (tla_sq1_mk 0 ((as const (Array Int Int)) 0)))
           (= (select Peers tla_remote__85) true))
      (= (select network__dom tla_remote__85) true))) (forall ((tla_local__84 Int))
  (=> (= (select Peers tla_local__84) true)
      (= (select network__dom tla_local__84) true))) (forall ((tla_remote__9__76 Int) (tla_local__8__75 Int))
  (=> (and true
           (= (select Peers tla_local__8__75) true)
           true
           (= (select Peers tla_remote__9__76) true)
           (not (= tla_local__8__75 tla_remote__9__76))
           (= (select connstate__map tla_local__8__75) 7))
      (= (select network__dom tla_remote__9__76) true))) (forall ((tla_remote__9__76 Int) (tla_local__8__75 Int))
  (=> (and true
           (= (select Peers tla_local__8__75) true)
           true
           (= (select Peers tla_remote__9__76) true)
           (not (= tla_local__8__75 tla_remote__9__76)))
      (= (select connstate__dom tla_local__8__75) true))) (forall ((tla_remote__9__74 Int) (tla_local__8__73 Int))
  (=> (and true
           (= (select Peers tla_local__8__73) true)
           true
           (= (select Peers tla_remote__9__74) true)
           (not (= tla_local__8__73 tla_remote__9__74))
           (= (select connstate__map tla_local__8__73) 10))
      (= (select network__dom tla_remote__9__74) true))) (forall ((tla_remote__9__74 Int) (tla_local__8__73 Int))
  (=> (and true
           (= (select Peers tla_local__8__73) true)
           true
           (= (select Peers tla_remote__9__74) true)
           (not (= tla_local__8__73 tla_remote__9__74)))
      (= (select connstate__dom tla_local__8__73) true))) (forall ((tla_remote__9__72 Int) (tla_local__8__71 Int))
  (=> (and true
           (= (select Peers tla_local__8__71) true)
           true
           (= (select Peers tla_remote__9__72) true)
           (not (= tla_local__8__71 tla_remote__9__72))
           (= (select connstate__map tla_local__8__71) 5))
      (= (select network__dom tla_remote__9__72) true))) (forall ((tla_remote__9__72 Int) (tla_local__8__71 Int))
  (=> (and true
           (= (select Peers tla_local__8__71) true)
           true
           (= (select Peers tla_remote__9__72) true)
           (not (= tla_local__8__71 tla_remote__9__72)))
      (= (select connstate__dom tla_local__8__71) true))) (forall ((tla_remote__9__70 Int) (tla_local__8__69 Int))
  (=> (and true
           (= (select Peers tla_local__8__69) true)
           true
           (= (select Peers tla_remote__9__70) true)
           (not (= tla_local__8__69 tla_remote__9__70)))
      (= (select connstate__dom tla_local__8__69) true))) (forall ((tla_remote__9__68 Int) (tla_local__8__67 Int))
  (=> (and true
           (= (select Peers tla_local__8__67) true)
           true
           (= (select Peers tla_remote__9__68) true)
           (not (= tla_local__8__67 tla_remote__9__68))
           (= (select connstate__map tla_local__8__67) 3))
      (= (select network__dom tla_remote__9__68) true))) (forall ((tla_remote__9__68 Int) (tla_local__8__67 Int))
  (=> (and true
           (= (select Peers tla_local__8__67) true)
           true
           (= (select Peers tla_remote__9__68) true)
           (not (= tla_local__8__67 tla_remote__9__68)))
      (= (select connstate__dom tla_local__8__67) true))) (forall ((tla_remote__9__66 Int) (tla_local__8__65 Int))
  (=> (and true
           (= (select Peers tla_local__8__65) true)
           true
           (= (select Peers tla_remote__9__66) true)
           (not (= tla_local__8__65 tla_remote__9__66)))
      (= (select connstate__dom tla_local__8__65) true))) (forall ((tla_remote__9__64 Int) (tla_local__8__63 Int))
  (=> (and true
           (= (select Peers tla_local__8__63) true)
           true
           (= (select Peers tla_remote__9__64) true)
           (not (= tla_local__8__63 tla_remote__9__64)))
      (= (select connstate__dom tla_local__8__63) true))) (forall ((tla_remote__9__62 Int) (tla_local__8__61 Int))
  (=> (and true
           (= (select Peers tla_local__8__61) true)
           true
           (= (select Peers tla_remote__9__62) true)
           (not (= tla_local__8__61 tla_remote__9__62))
           (= (select connstate__map tla_local__8__61) 16))
      (= (select network__dom tla_remote__9__62) true))) (forall ((tla_remote__9__62 Int) (tla_local__8__61 Int))
  (=> (and true
           (= (select Peers tla_local__8__61) true)
           true
           (= (select Peers tla_remote__9__62) true)
           (not (= tla_local__8__61 tla_remote__9__62)))
      (= (select connstate__dom tla_local__8__61) true))) (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
  (=> (and true
           (= (select Peers tla_local__6__57) true)
           true
           (= (select Peers tla_remote__7__58) true)
           (not (= tla_local__6__57 tla_remote__7__58))
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar113| Int))
             (= (ite (= 1 |#tvar113|) 6 0)
                (ite (and (<= 1 |#tvar113|)
                          (<= |#tvar113|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__6__57))
                             (- (+ |#tvar113| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__6__57)) 1))) (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
  (=> (and true
           (= (select Peers tla_local__6__57) true)
           true
           (= (select Peers tla_remote__7__58) true)
           (not (= tla_local__6__57 tla_remote__7__58))
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar114| Int))
             (= (ite (= 1 |#tvar114|) 6 0)
                (ite (and (<= 1 |#tvar114|)
                          (<= |#tvar114|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__6__57))
                             (- (+ |#tvar114| 1) 1))
                     0))))
      (= (select network__dom tla_local__6__57) true))) (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
  (=> (and true
           (= (select Peers tla_local__6__57) true)
           true
           (= (select Peers tla_remote__7__58) true)
           (not (= tla_local__6__57 tla_remote__7__58)))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  6)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       6)))
                   (tla_sq1_len_val (select network__map tla_local__6__57))))))) (forall ((tla_remote__7__58 Int) (tla_local__6__57 Int))
  (=> (and true
           (= (select Peers tla_local__6__57) true)
           true
           (= (select Peers tla_remote__7__58) true)
           (not (= tla_local__6__57 tla_remote__7__58)))
      (= (select network__dom tla_local__6__57) true))) (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
  (=> (and true
           (= (select Peers tla_local__6__53) true)
           true
           (= (select Peers tla_remote__7__54) true)
           (not (= tla_local__6__53 tla_remote__7__54))
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar115| Int))
             (= (ite (= 1 |#tvar115|) 6 0)
                (ite (and (<= 1 |#tvar115|)
                          (<= |#tvar115|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__6__53))
                             (- (+ |#tvar115| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__6__53)) 1))) (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
  (=> (and true
           (= (select Peers tla_local__6__53) true)
           true
           (= (select Peers tla_remote__7__54) true)
           (not (= tla_local__6__53 tla_remote__7__54))
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar116| Int))
             (= (ite (= 1 |#tvar116|) 6 0)
                (ite (and (<= 1 |#tvar116|)
                          (<= |#tvar116|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__6__53))
                             (- (+ |#tvar116| 1) 1))
                     0))))
      (= (select network__dom tla_local__6__53) true))) (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
  (=> (and true
           (= (select Peers tla_local__6__53) true)
           true
           (= (select Peers tla_remote__7__54) true)
           (not (= tla_local__6__53 tla_remote__7__54)))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  6)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       6)))
                   (tla_sq1_len_val (select network__map tla_local__6__53))))))) (forall ((tla_remote__7__54 Int) (tla_local__6__53 Int))
  (=> (and true
           (= (select Peers tla_local__6__53) true)
           true
           (= (select Peers tla_remote__7__54) true)
           (not (= tla_local__6__53 tla_remote__7__54)))
      (= (select network__dom tla_local__6__53) true))) (forall ((tla_remote__7__52 Int) (tla_local__6__51 Int))
  (=> (and true
           (= (select Peers tla_local__6__51) true)
           true
           (= (select Peers tla_remote__7__52) true)
           (not (= tla_local__6__51 tla_remote__7__52))
           (= (select tcb__map tla_local__6__51) true))
      (= (select network__dom tla_remote__7__52) true))) (forall ((tla_remote__7__52 Int) (tla_local__6__51 Int))
  (=> (and true
           (= (select Peers tla_local__6__51) true)
           true
           (= (select Peers tla_remote__7__52) true)
           (not (= tla_local__6__51 tla_remote__7__52)))
      (= (select tcb__dom tla_local__6__51) true))) (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
  (=> (and true
           (= (select Peers tla_local__4__47) true)
           true
           (= (select Peers tla_remote__5__48) true)
           (not (= tla_local__4__47 tla_remote__5__48))
           (= (select connstate__map tla_local__4__47) 11)
           (= 2
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                    (store (store ((as const
                                                                       (Array Int
                                                                              Int))
                                                                    0)
                                                                  1
                                                                  8)
                                                           2
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                      (store (store ((as const
                                                                         (Array Int
                                                                                Int))
                                                                      0)
                                                                    1
                                                                    8)
                                                             2
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar117| Int))
             (= (ite (= 2 |#tvar117|) 9 (ite (= 1 |#tvar117|) 8 0))
                (ite (and (<= 1 |#tvar117|)
                          (<= |#tvar117|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                    (store (store ((as const
                                                                                       (Array Int
                                                                                              Int))
                                                                                    0)
                                                                                  1
                                                                                  8)
                                                                           2
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                      (store (store ((as const
                                                                                         (Array Int
                                                                                                Int))
                                                                                      0)
                                                                                    1
                                                                                    8)
                                                                             2
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__47))
                             (- (+ |#tvar117| 1) 1))
                     0))))
      (=> (>= (tla_sq1_len_val (select network__map tla_local__4__47)) 3)
          (and (<= 1 3)
               (<= (tla_sq1_len_val (select network__map tla_local__4__47))
                   (tla_sq1_len_val (select network__map tla_local__4__47))))))) (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
  (=> (and true
           (= (select Peers tla_local__4__47) true)
           true
           (= (select Peers tla_remote__5__48) true)
           (not (= tla_local__4__47 tla_remote__5__48))
           (= (select connstate__map tla_local__4__47) 11)
           (= 2
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                    (store (store ((as const
                                                                       (Array Int
                                                                              Int))
                                                                    0)
                                                                  1
                                                                  8)
                                                           2
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                      (store (store ((as const
                                                                         (Array Int
                                                                                Int))
                                                                      0)
                                                                    1
                                                                    8)
                                                             2
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar118| Int))
             (= (ite (= 2 |#tvar118|) 9 (ite (= 1 |#tvar118|) 8 0))
                (ite (and (<= 1 |#tvar118|)
                          (<= |#tvar118|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                    (store (store ((as const
                                                                                       (Array Int
                                                                                              Int))
                                                                                    0)
                                                                                  1
                                                                                  8)
                                                                           2
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                      (store (store ((as const
                                                                                         (Array Int
                                                                                                Int))
                                                                                      0)
                                                                                    1
                                                                                    8)
                                                                             2
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__47))
                             (- (+ |#tvar118| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__47) true))) (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
  (=> (and true
           (= (select Peers tla_local__4__47) true)
           true
           (= (select Peers tla_remote__5__48) true)
           (not (= tla_local__4__47 tla_remote__5__48))
           (= (select connstate__map tla_local__4__47) 11)
           (= 2
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                    (store (store ((as const
                                                                       (Array Int
                                                                              Int))
                                                                    0)
                                                                  1
                                                                  8)
                                                           2
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                      (store (store ((as const
                                                                         (Array Int
                                                                                Int))
                                                                      0)
                                                                    1
                                                                    8)
                                                             2
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar119| Int))
             (= (ite (= 2 |#tvar119|) 9 (ite (= 1 |#tvar119|) 8 0))
                (ite (and (<= 1 |#tvar119|)
                          (<= |#tvar119|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 2
                                                                    (store (store ((as const
                                                                                       (Array Int
                                                                                              Int))
                                                                                    0)
                                                                                  1
                                                                                  8)
                                                                           2
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 2
                                                                      (store (store ((as const
                                                                                         (Array Int
                                                                                                Int))
                                                                                      0)
                                                                                    1
                                                                                    8)
                                                                             2
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__47))
                             (- (+ |#tvar119| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__48) true))) (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
  (=> (and true
           (= (select Peers tla_local__4__47) true)
           true
           (= (select Peers tla_remote__5__48) true)
           (not (= tla_local__4__47 tla_remote__5__48))
           (= (select connstate__map tla_local__4__47) 11))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 2
                                           (store (store ((as const
                                                              (Array Int Int))
                                                           0)
                                                         1
                                                         8)
                                                  2
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 2
                                                (store (store ((as const
                                                                   (Array Int
                                                                          Int))
                                                                0)
                                                              1
                                                              8)
                                                       2
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__4__47))))))) (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
  (=> (and true
           (= (select Peers tla_local__4__47) true)
           true
           (= (select Peers tla_remote__5__48) true)
           (not (= tla_local__4__47 tla_remote__5__48))
           (= (select connstate__map tla_local__4__47) 11))
      (= (select network__dom tla_local__4__47) true))) (forall ((tla_remote__5__48 Int) (tla_local__4__47 Int))
  (=> (and true
           (= (select Peers tla_local__4__47) true)
           true
           (= (select Peers tla_remote__5__48) true)
           (not (= tla_local__4__47 tla_remote__5__48)))
      (= (select connstate__dom tla_local__4__47) true))) (forall ((tla_remote__5__46 Int) (tla_local__4__45 Int))
  (=> (and true
           (= (select Peers tla_local__4__45) true)
           true
           (= (select Peers tla_remote__5__46) true)
           (not (= tla_local__4__45 tla_remote__5__46))
           (= (select connstate__map tla_local__4__45) 14))
      (= (select tcb__dom tla_local__4__45) true))) (forall ((tla_remote__5__46 Int) (tla_local__4__45 Int))
  (=> (and true
           (= (select Peers tla_local__4__45) true)
           true
           (= (select Peers tla_remote__5__46) true)
           (not (= tla_local__4__45 tla_remote__5__46)))
      (= (select connstate__dom tla_local__4__45) true))) (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
  (=> (and true
           (= (select Peers tla_local__4__41) true)
           true
           (= (select Peers tla_remote__5__42) true)
           (not (= tla_local__4__41 tla_remote__5__42))
           (= (select connstate__map tla_local__4__41) 15)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar120| Int))
             (= (ite (= 1 |#tvar120|) 9 0)
                (ite (and (<= 1 |#tvar120|)
                          (<= |#tvar120|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__41))
                             (- (+ |#tvar120| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__41)) 1))) (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
  (=> (and true
           (= (select Peers tla_local__4__41) true)
           true
           (= (select Peers tla_remote__5__42) true)
           (not (= tla_local__4__41 tla_remote__5__42))
           (= (select connstate__map tla_local__4__41) 15)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar121| Int))
             (= (ite (= 1 |#tvar121|) 9 0)
                (ite (and (<= 1 |#tvar121|)
                          (<= |#tvar121|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__41))
                             (- (+ |#tvar121| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__41) true))) (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
  (=> (and true
           (= (select Peers tla_local__4__41) true)
           true
           (= (select Peers tla_remote__5__42) true)
           (not (= tla_local__4__41 tla_remote__5__42))
           (= (select connstate__map tla_local__4__41) 15))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__4__41))))))) (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
  (=> (and true
           (= (select Peers tla_local__4__41) true)
           true
           (= (select Peers tla_remote__5__42) true)
           (not (= tla_local__4__41 tla_remote__5__42))
           (= (select connstate__map tla_local__4__41) 15))
      (= (select network__dom tla_local__4__41) true))) (forall ((tla_remote__5__42 Int) (tla_local__4__41 Int))
  (=> (and true
           (= (select Peers tla_local__4__41) true)
           true
           (= (select Peers tla_remote__5__42) true)
           (not (= tla_local__4__41 tla_remote__5__42)))
      (= (select connstate__dom tla_local__4__41) true))) (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
  (=> (and true
           (= (select Peers tla_local__4__37) true)
           true
           (= (select Peers tla_remote__5__38) true)
           (not (= tla_local__4__37 tla_remote__5__38))
           (= (select connstate__map tla_local__4__37) 12)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar122| Int))
             (= (ite (= 1 |#tvar122|) 9 0)
                (ite (and (<= 1 |#tvar122|)
                          (<= |#tvar122|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__37))
                             (- (+ |#tvar122| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__37)) 1))) (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
  (=> (and true
           (= (select Peers tla_local__4__37) true)
           true
           (= (select Peers tla_remote__5__38) true)
           (not (= tla_local__4__37 tla_remote__5__38))
           (= (select connstate__map tla_local__4__37) 12)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar123| Int))
             (= (ite (= 1 |#tvar123|) 9 0)
                (ite (and (<= 1 |#tvar123|)
                          (<= |#tvar123|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__37))
                             (- (+ |#tvar123| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__37) true))) (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
  (=> (and true
           (= (select Peers tla_local__4__37) true)
           true
           (= (select Peers tla_remote__5__38) true)
           (not (= tla_local__4__37 tla_remote__5__38))
           (= (select connstate__map tla_local__4__37) 12))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__4__37))))))) (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
  (=> (and true
           (= (select Peers tla_local__4__37) true)
           true
           (= (select Peers tla_remote__5__38) true)
           (not (= tla_local__4__37 tla_remote__5__38))
           (= (select connstate__map tla_local__4__37) 12))
      (= (select network__dom tla_local__4__37) true))) (forall ((tla_remote__5__38 Int) (tla_local__4__37 Int))
  (=> (and true
           (= (select Peers tla_local__4__37) true)
           true
           (= (select Peers tla_remote__5__38) true)
           (not (= tla_local__4__37 tla_remote__5__38)))
      (= (select connstate__dom tla_local__4__37) true))) (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
  (=> (and true
           (= (select Peers tla_local__4__33) true)
           true
           (= (select Peers tla_remote__5__34) true)
           (not (= tla_local__4__33 tla_remote__5__34))
           (= (select connstate__map tla_local__4__33) 13)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar124| Int))
             (= (ite (= 1 |#tvar124|) 8 0)
                (ite (and (<= 1 |#tvar124|)
                          (<= |#tvar124|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__33))
                             (- (+ |#tvar124| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__33)) 1))) (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
  (=> (and true
           (= (select Peers tla_local__4__33) true)
           true
           (= (select Peers tla_remote__5__34) true)
           (not (= tla_local__4__33 tla_remote__5__34))
           (= (select connstate__map tla_local__4__33) 13)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar125| Int))
             (= (ite (= 1 |#tvar125|) 8 0)
                (ite (and (<= 1 |#tvar125|)
                          (<= |#tvar125|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__33))
                             (- (+ |#tvar125| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__33) true))) (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
  (=> (and true
           (= (select Peers tla_local__4__33) true)
           true
           (= (select Peers tla_remote__5__34) true)
           (not (= tla_local__4__33 tla_remote__5__34))
           (= (select connstate__map tla_local__4__33) 13)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar126| Int))
             (= (ite (= 1 |#tvar126|) 8 0)
                (ite (and (<= 1 |#tvar126|)
                          (<= |#tvar126|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__33))
                             (- (+ |#tvar126| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__34) true))) (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
  (=> (and true
           (= (select Peers tla_local__4__33) true)
           true
           (= (select Peers tla_remote__5__34) true)
           (not (= tla_local__4__33 tla_remote__5__34))
           (= (select connstate__map tla_local__4__33) 13))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  8)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       8)))
                   (tla_sq1_len_val (select network__map tla_local__4__33))))))) (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
  (=> (and true
           (= (select Peers tla_local__4__33) true)
           true
           (= (select Peers tla_remote__5__34) true)
           (not (= tla_local__4__33 tla_remote__5__34))
           (= (select connstate__map tla_local__4__33) 13))
      (= (select network__dom tla_local__4__33) true))) (forall ((tla_remote__5__34 Int) (tla_local__4__33 Int))
  (=> (and true
           (= (select Peers tla_local__4__33) true)
           true
           (= (select Peers tla_remote__5__34) true)
           (not (= tla_local__4__33 tla_remote__5__34)))
      (= (select connstate__dom tla_local__4__33) true))) (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
  (=> (and true
           (= (select Peers tla_local__4__29) true)
           true
           (= (select Peers tla_remote__5__30) true)
           (not (= tla_local__4__29 tla_remote__5__30))
           (= (select connstate__map tla_local__4__29) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar127| Int))
             (= (ite (= 1 |#tvar127|) 9 0)
                (ite (and (<= 1 |#tvar127|)
                          (<= |#tvar127|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__29))
                             (- (+ |#tvar127| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__29)) 1))) (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
  (=> (and true
           (= (select Peers tla_local__4__29) true)
           true
           (= (select Peers tla_remote__5__30) true)
           (not (= tla_local__4__29 tla_remote__5__30))
           (= (select connstate__map tla_local__4__29) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           9)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             9)))
                         1)
                      1)
                   0))
           (forall ((|#tvar128| Int))
             (= (ite (= 1 |#tvar128|) 9 0)
                (ite (and (<= 1 |#tvar128|)
                          (<= |#tvar128|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           9)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             9)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__29))
                             (- (+ |#tvar128| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__29) true))) (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
  (=> (and true
           (= (select Peers tla_local__4__29) true)
           true
           (= (select Peers tla_remote__5__30) true)
           (not (= tla_local__4__29 tla_remote__5__30))
           (= (select connstate__map tla_local__4__29) 11))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  9)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       9)))
                   (tla_sq1_len_val (select network__map tla_local__4__29))))))) (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
  (=> (and true
           (= (select Peers tla_local__4__29) true)
           true
           (= (select Peers tla_remote__5__30) true)
           (not (= tla_local__4__29 tla_remote__5__30))
           (= (select connstate__map tla_local__4__29) 11))
      (= (select network__dom tla_local__4__29) true))) (forall ((tla_remote__5__30 Int) (tla_local__4__29 Int))
  (=> (and true
           (= (select Peers tla_local__4__29) true)
           true
           (= (select Peers tla_remote__5__30) true)
           (not (= tla_local__4__29 tla_remote__5__30)))
      (= (select connstate__dom tla_local__4__29) true))) (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
  (=> (and true
           (= (select Peers tla_local__4__25) true)
           true
           (= (select Peers tla_remote__5__26) true)
           (not (= tla_local__4__25 tla_remote__5__26))
           (= (select connstate__map tla_local__4__25) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar129| Int))
             (= (ite (= 1 |#tvar129|) 8 0)
                (ite (and (<= 1 |#tvar129|)
                          (<= |#tvar129|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__25))
                             (- (+ |#tvar129| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__25)) 1))) (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
  (=> (and true
           (= (select Peers tla_local__4__25) true)
           true
           (= (select Peers tla_remote__5__26) true)
           (not (= tla_local__4__25 tla_remote__5__26))
           (= (select connstate__map tla_local__4__25) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar130| Int))
             (= (ite (= 1 |#tvar130|) 8 0)
                (ite (and (<= 1 |#tvar130|)
                          (<= |#tvar130|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__25))
                             (- (+ |#tvar130| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__25) true))) (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
  (=> (and true
           (= (select Peers tla_local__4__25) true)
           true
           (= (select Peers tla_remote__5__26) true)
           (not (= tla_local__4__25 tla_remote__5__26))
           (= (select connstate__map tla_local__4__25) 11)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar131| Int))
             (= (ite (= 1 |#tvar131|) 8 0)
                (ite (and (<= 1 |#tvar131|)
                          (<= |#tvar131|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__25))
                             (- (+ |#tvar131| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__26) true))) (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
  (=> (and true
           (= (select Peers tla_local__4__25) true)
           true
           (= (select Peers tla_remote__5__26) true)
           (not (= tla_local__4__25 tla_remote__5__26))
           (= (select connstate__map tla_local__4__25) 11))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  8)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       8)))
                   (tla_sq1_len_val (select network__map tla_local__4__25))))))) (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
  (=> (and true
           (= (select Peers tla_local__4__25) true)
           true
           (= (select Peers tla_remote__5__26) true)
           (not (= tla_local__4__25 tla_remote__5__26))
           (= (select connstate__map tla_local__4__25) 11))
      (= (select network__dom tla_local__4__25) true))) (forall ((tla_remote__5__26 Int) (tla_local__4__25 Int))
  (=> (and true
           (= (select Peers tla_local__4__25) true)
           true
           (= (select Peers tla_remote__5__26) true)
           (not (= tla_local__4__25 tla_remote__5__26)))
      (= (select connstate__dom tla_local__4__25) true))) (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
  (=> (and true
           (= (select Peers tla_local__4__21) true)
           true
           (= (select Peers tla_remote__5__22) true)
           (not (= tla_local__4__21 tla_remote__5__22))
           (= (select connstate__map tla_local__4__21) 5)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar132| Int))
             (= (ite (= 1 |#tvar132|) 8 0)
                (ite (and (<= 1 |#tvar132|)
                          (<= |#tvar132|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__21))
                             (- (+ |#tvar132| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__21)) 1))) (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
  (=> (and true
           (= (select Peers tla_local__4__21) true)
           true
           (= (select Peers tla_remote__5__22) true)
           (not (= tla_local__4__21 tla_remote__5__22))
           (= (select connstate__map tla_local__4__21) 5)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar133| Int))
             (= (ite (= 1 |#tvar133|) 8 0)
                (ite (and (<= 1 |#tvar133|)
                          (<= |#tvar133|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__21))
                             (- (+ |#tvar133| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__21) true))) (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
  (=> (and true
           (= (select Peers tla_local__4__21) true)
           true
           (= (select Peers tla_remote__5__22) true)
           (not (= tla_local__4__21 tla_remote__5__22))
           (= (select connstate__map tla_local__4__21) 5)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           8)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             8)))
                         1)
                      1)
                   0))
           (forall ((|#tvar134| Int))
             (= (ite (= 1 |#tvar134|) 8 0)
                (ite (and (<= 1 |#tvar134|)
                          (<= |#tvar134|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           8)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             8)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__21))
                             (- (+ |#tvar134| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__22) true))) (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
  (=> (and true
           (= (select Peers tla_local__4__21) true)
           true
           (= (select Peers tla_remote__5__22) true)
           (not (= tla_local__4__21 tla_remote__5__22))
           (= (select connstate__map tla_local__4__21) 5))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  8)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       8)))
                   (tla_sq1_len_val (select network__map tla_local__4__21))))))) (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
  (=> (and true
           (= (select Peers tla_local__4__21) true)
           true
           (= (select Peers tla_remote__5__22) true)
           (not (= tla_local__4__21 tla_remote__5__22))
           (= (select connstate__map tla_local__4__21) 5))
      (= (select network__dom tla_local__4__21) true))) (forall ((tla_remote__5__22 Int) (tla_local__4__21 Int))
  (=> (and true
           (= (select Peers tla_local__4__21) true)
           true
           (= (select Peers tla_remote__5__22) true)
           (not (= tla_local__4__21 tla_remote__5__22)))
      (= (select connstate__dom tla_local__4__21) true))) (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
  (=> (and true
           (= (select Peers tla_local__4__17) true)
           true
           (= (select Peers tla_remote__5__18) true)
           (not (= tla_local__4__17 tla_remote__5__18))
           (= (select connstate__map tla_local__4__17) 7)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar135| Int))
             (= (ite (= 1 |#tvar135|) 1 0)
                (ite (and (<= 1 |#tvar135|)
                          (<= |#tvar135|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__17))
                             (- (+ |#tvar135| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__17)) 1))) (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
  (=> (and true
           (= (select Peers tla_local__4__17) true)
           true
           (= (select Peers tla_remote__5__18) true)
           (not (= tla_local__4__17 tla_remote__5__18))
           (= (select connstate__map tla_local__4__17) 7)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar136| Int))
             (= (ite (= 1 |#tvar136|) 1 0)
                (ite (and (<= 1 |#tvar136|)
                          (<= |#tvar136|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__17))
                             (- (+ |#tvar136| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__17) true))) (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
  (=> (and true
           (= (select Peers tla_local__4__17) true)
           true
           (= (select Peers tla_remote__5__18) true)
           (not (= tla_local__4__17 tla_remote__5__18))
           (= (select connstate__map tla_local__4__17) 7)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar137| Int))
             (= (ite (= 1 |#tvar137|) 1 0)
                (ite (and (<= 1 |#tvar137|)
                          (<= |#tvar137|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__17))
                             (- (+ |#tvar137| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__18) true))) (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
  (=> (and true
           (= (select Peers tla_local__4__17) true)
           true
           (= (select Peers tla_remote__5__18) true)
           (not (= tla_local__4__17 tla_remote__5__18))
           (= (select connstate__map tla_local__4__17) 7))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  1)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       1)))
                   (tla_sq1_len_val (select network__map tla_local__4__17))))))) (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
  (=> (and true
           (= (select Peers tla_local__4__17) true)
           true
           (= (select Peers tla_remote__5__18) true)
           (not (= tla_local__4__17 tla_remote__5__18))
           (= (select connstate__map tla_local__4__17) 7))
      (= (select network__dom tla_local__4__17) true))) (forall ((tla_remote__5__18 Int) (tla_local__4__17 Int))
  (=> (and true
           (= (select Peers tla_local__4__17) true)
           true
           (= (select Peers tla_remote__5__18) true)
           (not (= tla_local__4__17 tla_remote__5__18)))
      (= (select connstate__dom tla_local__4__17) true))) (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
  (=> (and true
           (= (select Peers tla_local__4__13) true)
           true
           (= (select Peers tla_remote__5__14) true)
           (not (= tla_local__4__13 tla_remote__5__14))
           (= (select connstate__map tla_local__4__13) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           4)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             4)))
                         1)
                      1)
                   0))
           (forall ((|#tvar138| Int))
             (= (ite (= 1 |#tvar138|) 4 0)
                (ite (and (<= 1 |#tvar138|)
                          (<= |#tvar138|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           4)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             4)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__13))
                             (- (+ |#tvar138| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__13)) 1))) (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
  (=> (and true
           (= (select Peers tla_local__4__13) true)
           true
           (= (select Peers tla_remote__5__14) true)
           (not (= tla_local__4__13 tla_remote__5__14))
           (= (select connstate__map tla_local__4__13) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           4)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             4)))
                         1)
                      1)
                   0))
           (forall ((|#tvar139| Int))
             (= (ite (= 1 |#tvar139|) 4 0)
                (ite (and (<= 1 |#tvar139|)
                          (<= |#tvar139|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           4)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             4)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__13))
                             (- (+ |#tvar139| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__13) true))) (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
  (=> (and true
           (= (select Peers tla_local__4__13) true)
           true
           (= (select Peers tla_remote__5__14) true)
           (not (= tla_local__4__13 tla_remote__5__14))
           (= (select connstate__map tla_local__4__13) 3))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  4)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       4)))
                   (tla_sq1_len_val (select network__map tla_local__4__13))))))) (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
  (=> (and true
           (= (select Peers tla_local__4__13) true)
           true
           (= (select Peers tla_remote__5__14) true)
           (not (= tla_local__4__13 tla_remote__5__14))
           (= (select connstate__map tla_local__4__13) 3))
      (= (select network__dom tla_local__4__13) true))) (forall ((tla_remote__5__14 Int) (tla_local__4__13 Int))
  (=> (and true
           (= (select Peers tla_local__4__13) true)
           true
           (= (select Peers tla_remote__5__14) true)
           (not (= tla_local__4__13 tla_remote__5__14)))
      (= (select connstate__dom tla_local__4__13) true))) (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
  (=> (and true
           (= (select Peers tla_local__4__9) true)
           true
           (= (select Peers tla_remote__5__10) true)
           (not (= tla_local__4__9 tla_remote__5__10))
           (= (select connstate__map tla_local__4__9) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar140| Int))
             (= (ite (= 1 |#tvar140|) 6 0)
                (ite (and (<= 1 |#tvar140|)
                          (<= |#tvar140|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__9))
                             (- (+ |#tvar140| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__9)) 1))) (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
  (=> (and true
           (= (select Peers tla_local__4__9) true)
           true
           (= (select Peers tla_remote__5__10) true)
           (not (= tla_local__4__9 tla_remote__5__10))
           (= (select connstate__map tla_local__4__9) 3)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           6)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             6)))
                         1)
                      1)
                   0))
           (forall ((|#tvar141| Int))
             (= (ite (= 1 |#tvar141|) 6 0)
                (ite (and (<= 1 |#tvar141|)
                          (<= |#tvar141|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           6)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             6)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__9))
                             (- (+ |#tvar141| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__9) true))) (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
  (=> (and true
           (= (select Peers tla_local__4__9) true)
           true
           (= (select Peers tla_remote__5__10) true)
           (not (= tla_local__4__9 tla_remote__5__10))
           (= (select connstate__map tla_local__4__9) 3))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  6)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       6)))
                   (tla_sq1_len_val (select network__map tla_local__4__9))))))) (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
  (=> (and true
           (= (select Peers tla_local__4__9) true)
           true
           (= (select Peers tla_remote__5__10) true)
           (not (= tla_local__4__9 tla_remote__5__10))
           (= (select connstate__map tla_local__4__9) 3))
      (= (select network__dom tla_local__4__9) true))) (forall ((tla_remote__5__10 Int) (tla_local__4__9 Int))
  (=> (and true
           (= (select Peers tla_local__4__9) true)
           true
           (= (select Peers tla_remote__5__10) true)
           (not (= tla_local__4__9 tla_remote__5__10)))
      (= (select connstate__dom tla_local__4__9) true))) (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
  (=> (and true
           (= (select Peers tla_local__4__5) true)
           true
           (= (select Peers tla_remote__5__6) true)
           (not (= tla_local__4__5 tla_remote__5__6))
           (= (select connstate__map tla_local__4__5) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           2)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             2)))
                         1)
                      1)
                   0))
           (forall ((|#tvar142| Int))
             (= (ite (= 1 |#tvar142|) 2 0)
                (ite (and (<= 1 |#tvar142|)
                          (<= |#tvar142|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           2)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             2)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__5))
                             (- (+ |#tvar142| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__5)) 1))) (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
  (=> (and true
           (= (select Peers tla_local__4__5) true)
           true
           (= (select Peers tla_remote__5__6) true)
           (not (= tla_local__4__5 tla_remote__5__6))
           (= (select connstate__map tla_local__4__5) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           2)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             2)))
                         1)
                      1)
                   0))
           (forall ((|#tvar143| Int))
             (= (ite (= 1 |#tvar143|) 2 0)
                (ite (and (<= 1 |#tvar143|)
                          (<= |#tvar143|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           2)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             2)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__5))
                             (- (+ |#tvar143| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__5) true))) (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
  (=> (and true
           (= (select Peers tla_local__4__5) true)
           true
           (= (select Peers tla_remote__5__6) true)
           (not (= tla_local__4__5 tla_remote__5__6))
           (= (select connstate__map tla_local__4__5) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           2)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             2)))
                         1)
                      1)
                   0))
           (forall ((|#tvar144| Int))
             (= (ite (= 1 |#tvar144|) 2 0)
                (ite (and (<= 1 |#tvar144|)
                          (<= |#tvar144|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           2)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             2)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__5))
                             (- (+ |#tvar144| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__6) true))) (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
  (=> (and true
           (= (select Peers tla_local__4__5) true)
           true
           (= (select Peers tla_remote__5__6) true)
           (not (= tla_local__4__5 tla_remote__5__6))
           (= (select connstate__map tla_local__4__5) 0))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  2)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       2)))
                   (tla_sq1_len_val (select network__map tla_local__4__5))))))) (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
  (=> (and true
           (= (select Peers tla_local__4__5) true)
           true
           (= (select Peers tla_remote__5__6) true)
           (not (= tla_local__4__5 tla_remote__5__6))
           (= (select connstate__map tla_local__4__5) 0))
      (= (select network__dom tla_local__4__5) true))) (forall ((tla_remote__5__6 Int) (tla_local__4__5 Int))
  (=> (and true
           (= (select Peers tla_local__4__5) true)
           true
           (= (select Peers tla_remote__5__6) true)
           (not (= tla_local__4__5 tla_remote__5__6)))
      (= (select connstate__dom tla_local__4__5) true))) (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
  (=> (and true
           (= (select Peers tla_local__4__1) true)
           true
           (= (select Peers tla_remote__5__2) true)
           (not (= tla_local__4__1 tla_remote__5__2))
           (= (select connstate__map tla_local__4__1) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar145| Int))
             (= (ite (= 1 |#tvar145|) 1 0)
                (ite (and (<= 1 |#tvar145|)
                          (<= |#tvar145|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__1))
                             (- (+ |#tvar145| 1) 1))
                     0))))
      (>= (tla_sq1_len_val (select network__map tla_local__4__1)) 1))) (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
  (=> (and true
           (= (select Peers tla_local__4__1) true)
           true
           (= (select Peers tla_remote__5__2) true)
           (not (= tla_local__4__1 tla_remote__5__2))
           (= (select connstate__map tla_local__4__1) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar146| Int))
             (= (ite (= 1 |#tvar146|) 1 0)
                (ite (and (<= 1 |#tvar146|)
                          (<= |#tvar146|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__1))
                             (- (+ |#tvar146| 1) 1))
                     0))))
      (= (select network__dom tla_local__4__1) true))) (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
  (=> (and true
           (= (select Peers tla_local__4__1) true)
           true
           (= (select Peers tla_remote__5__2) true)
           (not (= tla_local__4__1 tla_remote__5__2))
           (= (select connstate__map tla_local__4__1) 0)
           (= 1
              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                    (store ((as const
                                                                (Array Int Int))
                                                             0)
                                                           1
                                                           1)))
                       1)
                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                      (store ((as const
                                                                  (Array Int
                                                                         Int))
                                                               0)
                                                             1
                                                             1)))
                         1)
                      1)
                   0))
           (forall ((|#tvar147| Int))
             (= (ite (= 1 |#tvar147|) 1 0)
                (ite (and (<= 1 |#tvar147|)
                          (<= |#tvar147|
                              (ite (>= (tla_sq1_len_val (tla_sq1_mk 1
                                                                    (store ((as const
                                                                                (Array Int
                                                                                       Int))
                                                                             0)
                                                                           1
                                                                           1)))
                                       1)
                                   (+ (- (tla_sq1_len_val (tla_sq1_mk 1
                                                                      (store ((as const
                                                                                  (Array Int
                                                                                         Int))
                                                                               0)
                                                                             1
                                                                             1)))
                                         1)
                                      1)
                                   0)))
                     (select (tla_sq1_map_val (select network__map
                                                      tla_local__4__1))
                             (- (+ |#tvar147| 1) 1))
                     0))))
      (= (select network__dom tla_remote__5__2) true))) (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
  (=> (and true
           (= (select Peers tla_local__4__1) true)
           true
           (= (select Peers tla_remote__5__2) true)
           (not (= tla_local__4__1 tla_remote__5__2))
           (= (select connstate__map tla_local__4__1) 0))
      (=> (>= (tla_sq1_len_val (tla_sq1_mk 1
                                           (store ((as const (Array Int Int)) 0)
                                                  1
                                                  1)))
              1)
          (and (<= 1 1)
               (<= (tla_sq1_len_val (tla_sq1_mk 1
                                                (store ((as const
                                                            (Array Int Int))
                                                         0)
                                                       1
                                                       1)))
                   (tla_sq1_len_val (select network__map tla_local__4__1))))))) (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
  (=> (and true
           (= (select Peers tla_local__4__1) true)
           true
           (= (select Peers tla_remote__5__2) true)
           (not (= tla_local__4__1 tla_remote__5__2))
           (= (select connstate__map tla_local__4__1) 0))
      (= (select network__dom tla_local__4__1) true))) (forall ((tla_remote__5__2 Int) (tla_local__4__1 Int))
  (=> (and true
           (= (select Peers tla_local__4__1) true)
           true
           (= (select Peers tla_remote__5__2) true)
           (not (= tla_local__4__1 tla_remote__5__2)))
      (= (select connstate__dom tla_local__4__1) true))))))
(check-sat)
