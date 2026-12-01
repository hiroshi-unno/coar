; The problem "TypeOK" of the TLA+ specification benchmarks/TLA/tlaplus-examples/tcp__tcp/tcp.tla,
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
                     (and true
                          (= (select Peers tla_y__142) true)
                          true
                          (= (select Peers tla_y__141) true)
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
              (and (forall ((tla_z__80 Int))
                     (=> true
                         (and (=> (= (select tcb__dom tla_z__80) true)
                                  (= (select Peers tla_z__80) true))
                              (=> (= (select Peers tla_z__80) true)
                                  (= (select tcb__dom tla_z__80) true)))))
                   (forall ((tla_z__80 Int))
                     (=> (and true (= (select Peers tla_z__80) true)) true))
                   (forall ((tla_z__80 Int))
                     (=> (not (= (select tcb__dom tla_z__80) true))
                         (= (select tcb__map tla_z__80) false)))
                   (forall ((tla_z__81 Int))
                     (=> true
                         (and (=> (= (select connstate__dom tla_z__81) true)
                                  (= (select Peers tla_z__81) true))
                              (=> (= (select Peers tla_z__81) true)
                                  (= (select connstate__dom tla_z__81) true)))))
                   (forall ((tla_z__81 Int))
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
                             (= (select connstate__map tla_z__81) 14))))
                   (forall ((tla_z__81 Int))
                     (=> (not (= (select connstate__dom tla_z__81) true))
                         (= (select connstate__map tla_z__81) 0)))
                   (forall ((tla_z__82 Int))
                     (=> true
                         (and (=> (= (select network__dom tla_z__82) true)
                                  (= (select Peers tla_z__82) true))
                              (=> (= (select Peers tla_z__82) true)
                                  (= (select network__dom tla_z__82) true)))))
                   (forall ((tla_z__82 Int))
                     (=> (and true (= (select Peers tla_z__82) true))
                         (forall ((tla_i__83 Int))
                           (=> (and (<= 1 tla_i__83)
                                    (<= tla_i__83
                                        (tla_sq1_len_val (select network__map
                                                                 tla_z__82))))
                               (or (= (select (tla_sq1_map_val (select network__map
                                                                       tla_z__82))
                                              tla_i__83)
                                      1)
                                   (= (select (tla_sq1_map_val (select network__map
                                                                       tla_z__82))
                                              tla_i__83)
                                      2)
                                   (= (select (tla_sq1_map_val (select network__map
                                                                       tla_z__82))
                                              tla_i__83)
                                      4)
                                   (= (select (tla_sq1_map_val (select network__map
                                                                       tla_z__82))
                                              tla_i__83)
                                      6)
                                   (= (select (tla_sq1_map_val (select network__map
                                                                       tla_z__82))
                                              tla_i__83)
                                      8)
                                   (= (select (tla_sq1_map_val (select network__map
                                                                       tla_z__82))
                                              tla_i__83)
                                      9))))))
                   (forall ((tla_z__82 Int))
                     (=> (not (= (select network__dom tla_z__82) true))
                         (= (select network__map tla_z__82)
                            (tla_sq1_mk 0 ((as const (Array Int Int)) 0)))))
                   (Inv Peers
                        tcb__dom
                        tcb__map
                        network__dom
                        network__map
                        connstate__dom
                        connstate__map)
                   (forall ((tla_local__4__1 Int) (tla_remote__5__2 Int))
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__1) true)
                                        true
                                        (= (select Peers tla_remote__5__2) true)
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
                              (forall ((|#tvar203| Int))
                                (= (ite (= 1 |#tvar203|) 1 0)
                                   (ite (and (<= 1 |#tvar203|)
                                             (<= |#tvar203|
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
                                                (- (+ |#tvar203| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__5) true)
                                        true
                                        (= (select Peers tla_remote__5__6) true)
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
                              (forall ((|#tvar202| Int))
                                (= (ite (= 1 |#tvar202|) 2 0)
                                   (ite (and (<= 1 |#tvar202|)
                                             (<= |#tvar202|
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
                                                (- (+ |#tvar202| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__9) true)
                                        true
                                        (= (select Peers tla_remote__5__10)
                                           true)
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
                              (forall ((|#tvar201| Int))
                                (= (ite (= 1 |#tvar201|) 6 0)
                                   (ite (and (<= 1 |#tvar201|)
                                             (<= |#tvar201|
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
                                                (- (+ |#tvar201| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__13) true)
                                        true
                                        (= (select Peers tla_remote__5__14)
                                           true)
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
                              (forall ((|#tvar200| Int))
                                (= (ite (= 1 |#tvar200|) 4 0)
                                   (ite (and (<= 1 |#tvar200|)
                                             (<= |#tvar200|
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
                                                (- (+ |#tvar200| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__17) true)
                                        true
                                        (= (select Peers tla_remote__5__18)
                                           true)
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
                              (forall ((|#tvar199| Int))
                                (= (ite (= 1 |#tvar199|) 1 0)
                                   (ite (and (<= 1 |#tvar199|)
                                             (<= |#tvar199|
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
                                                (- (+ |#tvar199| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__21) true)
                                        true
                                        (= (select Peers tla_remote__5__22)
                                           true)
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
                              (forall ((|#tvar198| Int))
                                (= (ite (= 1 |#tvar198|) 8 0)
                                   (ite (and (<= 1 |#tvar198|)
                                             (<= |#tvar198|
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
                                                (- (+ |#tvar198| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__25) true)
                                        true
                                        (= (select Peers tla_remote__5__26)
                                           true)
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
                              (forall ((|#tvar197| Int))
                                (= (ite (= 1 |#tvar197|) 8 0)
                                   (ite (and (<= 1 |#tvar197|)
                                             (<= |#tvar197|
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
                                                (- (+ |#tvar197| 1) 1))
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__29) true)
                                        true
                                        (= (select Peers tla_remote__5__30)
                                           true)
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
                              (forall ((|#tvar196| Int))
                                (= (ite (= 1 |#tvar196|) 9 0)
                                   (ite (and (<= 1 |#tvar196|)
                                             (<= |#tvar196|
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
                                                (- (+ |#tvar196| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__4__33) true)
                                   true
                                   (= (select Peers tla_remote__5__34) true)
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
                              (forall ((|#tvar195| Int))
                                (= (ite (= 1 |#tvar195|) 8 0)
                                   (ite (and (<= 1 |#tvar195|)
                                             (<= |#tvar195|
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
                                                (- (+ |#tvar195| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__4__37) true)
                                   true
                                   (= (select Peers tla_remote__5__38) true)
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
                              (forall ((|#tvar194| Int))
                                (= (ite (= 1 |#tvar194|) 9 0)
                                   (ite (and (<= 1 |#tvar194|)
                                             (<= |#tvar194|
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
                                                (- (+ |#tvar194| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__4__41) true)
                                   true
                                   (= (select Peers tla_remote__5__42) true)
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
                              (forall ((|#tvar193| Int))
                                (= (ite (= 1 |#tvar193|) 9 0)
                                   (ite (and (<= 1 |#tvar193|)
                                             (<= |#tvar193|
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
                                                (- (+ |#tvar193| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__4__45) true)
                                   true
                                   (= (select Peers tla_remote__5__46) true)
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
                     (=> (and (and (and true
                                        (= (select Peers tla_local__4__47) true)
                                        true
                                        (= (select Peers tla_remote__5__48)
                                           true)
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
                              (forall ((|#tvar192| Int))
                                (= (ite (= 2 |#tvar192|)
                                        9
                                        (ite (= 1 |#tvar192|) 8 0))
                                   (ite (and (<= 1 |#tvar192|)
                                             (<= |#tvar192|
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
                                                (- (+ |#tvar192| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__6__51) true)
                                   true
                                   (= (select Peers tla_remote__7__52) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__6__53) true)
                                   true
                                   (= (select Peers tla_remote__7__54) true)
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
                              (forall ((|#tvar191| Int))
                                (= (ite (= 1 |#tvar191|) 6 0)
                                   (ite (and (<= 1 |#tvar191|)
                                             (<= |#tvar191|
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
                                                (- (+ |#tvar191| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__6__57) true)
                                   true
                                   (= (select Peers tla_remote__7__58) true)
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
                              (forall ((|#tvar190| Int))
                                (= (ite (= 1 |#tvar190|) 6 0)
                                   (ite (and (<= 1 |#tvar190|)
                                             (<= |#tvar190|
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
                                                (- (+ |#tvar190| 1) 1))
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__61) true)
                                   true
                                   (= (select Peers tla_remote__9__62) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__63) true)
                                   true
                                   (= (select Peers tla_remote__9__64) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__65) true)
                                   true
                                   (= (select Peers tla_remote__9__66) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__67) true)
                                   true
                                   (= (select Peers tla_remote__9__68) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__69) true)
                                   true
                                   (= (select Peers tla_remote__9__70) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__71) true)
                                   true
                                   (= (select Peers tla_remote__9__72) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__73) true)
                                   true
                                   (= (select Peers tla_remote__9__74) true)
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
                     (=> (and (and true
                                   (= (select Peers tla_local__8__75) true)
                                   true
                                   (= (select Peers tla_remote__9__76) true)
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
                     (= (select connstate__map tla_local__84) 5))))))))))
(check-sat)
