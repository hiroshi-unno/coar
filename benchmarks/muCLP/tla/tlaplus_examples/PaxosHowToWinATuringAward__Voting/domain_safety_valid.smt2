; The problem "domain safety" of the TLA+ specification benchmarks/TLA/tlaplus-examples/PaxosHowToWinATuringAward__Voting/Voting.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_dt1| 0)) (((tla_dt1_mk (tla_dt1_1_val Int) (tla_dt1_2_val Int)))))
(declare-fun Inv
             ((Array Int Bool)
              (Array Int Bool)
              (Array (Array Int Bool) Bool)
              (Array Int Bool)
              (Array Int Int)
              (Array Int Bool)
              (Array Int
                     (Array |tla_dt1| Bool)))
             Bool)
(declare-fun nu () Bool)
(assert (forall ((Acceptor (Array Int Bool))
         (Value (Array Int Bool))
         (Quorum (Array (Array Int Bool) Bool)))
  (=> (and (forall ((tla_Q__18 (Array Int Bool)))
             (=> (and true (= (select Quorum tla_Q__18) true))
                 (forall ((tla_z__19 Int))
                   (=> (and true (= (select tla_Q__18 tla_z__19) true))
                       (= (select Acceptor tla_z__19) true)))))
           (forall ((tla_Q1__20 (Array Int Bool)))
             (=> (and true (= (select Quorum tla_Q1__20) true))
                 (forall ((tla_Q2__21 (Array Int Bool)))
                   (=> (and true (= (select Quorum tla_Q2__21) true))
                       (not (forall ((|#tvar1| Int))
                              (= (and (= (select tla_Q1__20 |#tvar1|) true)
                                      (= (select tla_Q2__21 |#tvar1|) true))
                                 false))))))))
      (=> true
          (Inv Acceptor
               Value
               Quorum
               Acceptor
               (lambda ((tla_a__2__16 Int))
                 (ite (select Acceptor tla_a__2__16) (- 1) 0))
               Acceptor
               (lambda ((tla_a__1__17 Int))
                 (ite (select Acceptor tla_a__1__17)
                      ((as const
                           (Array |tla_dt1|
                                  Bool))
                        false)
                      ((as const
                           (Array |tla_dt1|
                                  Bool))
                        false))))))))
(assert (and nu
     (forall ((Acceptor (Array Int Bool))
              (Value (Array Int Bool))
              (Quorum (Array (Array Int Bool) Bool))
              (maxBal__dom (Array Int Bool))
              (maxBal__map (Array Int Int))
              (votes__dom (Array Int Bool))
              (votes__map (Array Int
                                 (Array |tla_dt1|
                                        Bool))))
       (= (Inv Acceptor
               Value
               Quorum
               maxBal__dom
               maxBal__map
               votes__dom
               votes__map)
          (=> (and (forall ((tla_Q__18 (Array Int Bool)))
                     (=> (and true (= (select Quorum tla_Q__18) true))
                         (forall ((tla_z__19 Int))
                           (=> (and true (= (select tla_Q__18 tla_z__19) true))
                               (= (select Acceptor tla_z__19) true)))))
                   (forall ((tla_Q1__20 (Array Int Bool)))
                     (=> (and true (= (select Quorum tla_Q1__20) true))
                         (forall ((tla_Q2__21 (Array Int Bool)))
                           (=> (and true (= (select Quorum tla_Q2__21) true))
                               (not (forall ((|#tvar0| Int))
                                      (= (and (= (select tla_Q1__20 |#tvar0|)
                                                 true)
                                              (= (select tla_Q2__21 |#tvar0|)
                                                 true))
                                         false))))))))
              (and (forall ((tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and (and (and true
                                        (= (select Acceptor tla_a__3__3) true)
                                        (and true (>= tla_b__4__4 0))
                                        true
                                        (= (select Value tla_v__5__5) true))
                                   (<= (select maxBal__map tla_a__3__3)
                                       tla_b__4__4))
                              (forall ((tla_vt__6__6 |tla_dt1|))
                                (=> (and true
                                         (= (select (select votes__map
                                                            tla_a__3__3)
                                                    tla_vt__6__6)
                                            true))
                                    (not (= (tla_dt1_1_val tla_vt__6__6)
                                            tla_b__4__4))))
                              (forall ((tla_c__7__7 Int))
                                (=> (and true
                                         (= (select Acceptor tla_c__7__7) true)
                                         (not (= tla_c__7__7 tla_a__3__3)))
                                    (forall ((tla_vt__8__8 |tla_dt1|))
                                      (=> (and true
                                               (= (select (select votes__map
                                                                  tla_c__7__7)
                                                          tla_vt__8__8)
                                                  true))
                                          (=> (= (tla_dt1_1_val tla_vt__8__8)
                                                 tla_b__4__4)
                                              (= (tla_dt1_2_val tla_vt__8__8)
                                                 tla_v__5__5))))))
                              (exists ((tla_Q__9__9 (Array Int Bool)))
                                (and (and true
                                            (= (select Quorum tla_Q__9__9) true))
                                       (forall ((tla_a__10__10 Int))
                                             (=> (and true
                                                      (= (select tla_Q__9__9
                                                                 tla_a__10__10)
                                                         true))
                                                 (>= (select maxBal__map
                                                             tla_a__10__10)
                                                     tla_b__4__4)))
                                       (exists ((tla_c__11__11 Int))
                                         (and (and true
                                                     (<= (- 1) tla_c__11__11)
                                                     (<= tla_c__11__11
                                                         (- tla_b__4__4 1)))
                                                (=> (not (= tla_c__11__11 (- 1)))
                                                    (exists ((tla_a__12__12 Int))
                                                      (and (and true
                                                                (= (select tla_Q__9__9
                                                                           tla_a__12__12)
                                                                   true))
                                                           (= (select (select votes__map
                                                                              tla_a__12__12)
                                                                      (tla_dt1_mk tla_c__11__11
                                                                                  tla_v__5__5))
                                                              true))))
                                                (forall ((tla_d__13__13 Int))
                                                      (=> (and true
                                                               (<= (+ tla_c__11__11
                                                                      1)
                                                                   tla_d__13__13)
                                                               (<= tla_d__13__13
                                                                   (- tla_b__4__4
                                                                      1)))
                                                          (forall ((tla_a__14__14 Int))
                                                            (=> (and true
                                                                     (= (select tla_Q__9__9
                                                                                tla_a__14__14)
                                                                        true))
                                                                (forall ((tla_v__15__15 Int))
                                                                  (=> (and true
                                                                           (= (select Value
                                                                                      tla_v__15__15)
                                                                              true))
                                                                      (not (= (select (select votes__map
                                                                                              tla_a__14__14)
                                                                                      (tla_dt1_mk tla_d__13__13
                                                                                                  tla_v__15__15))
                                                                              true)))))))))))))
                         (= (select votes__dom tla_a__3__3) true)))
                   (forall ((tla_v__15__15 Int)
                            (tla_a__14__14 Int)
                            (tla_d__13__13 Int)
                            (tla_c__11__11 Int)
                            (tla_Q__9__9 (Array Int Bool))
                            (tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and true
                              (= (select Acceptor tla_a__3__3) true)
                              (and true (>= tla_b__4__4 0))
                              true
                              (= (select Value tla_v__5__5) true)
                              (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
                              (forall ((tla_vt__6__6 |tla_dt1|))
                                (=> (and true
                                         (= (select (select votes__map
                                                            tla_a__3__3)
                                                    tla_vt__6__6)
                                            true))
                                    (not (= (tla_dt1_1_val tla_vt__6__6)
                                            tla_b__4__4))))
                              (forall ((tla_c__7__7 Int))
                                (=> (and true
                                         (= (select Acceptor tla_c__7__7) true)
                                         (not (= tla_c__7__7 tla_a__3__3)))
                                    (forall ((tla_vt__8__8 |tla_dt1|))
                                      (=> (and true
                                               (= (select (select votes__map
                                                                  tla_c__7__7)
                                                          tla_vt__8__8)
                                                  true))
                                          (=> (= (tla_dt1_1_val tla_vt__8__8)
                                                 tla_b__4__4)
                                              (= (tla_dt1_2_val tla_vt__8__8)
                                                 tla_v__5__5))))))
                              true
                              (= (select Quorum tla_Q__9__9) true)
                              (forall ((tla_a__10__10 Int))
                                (=> (and true
                                         (= (select tla_Q__9__9 tla_a__10__10)
                                            true))
                                    (>= (select maxBal__map tla_a__10__10)
                                        tla_b__4__4)))
                              (and true
                                   (<= (- 1) tla_c__11__11)
                                   (<= tla_c__11__11 (- tla_b__4__4 1)))
                              (=> (not (= tla_c__11__11 (- 1)))
                                  (exists ((tla_a__12__12 Int))
                                    (and (and true
                                              (= (select tla_Q__9__9
                                                         tla_a__12__12)
                                                 true))
                                         (= (select (select votes__map
                                                            tla_a__12__12)
                                                    (tla_dt1_mk tla_c__11__11
                                                                tla_v__5__5))
                                            true))))
                              true
                              (<= (+ tla_c__11__11 1) tla_d__13__13)
                              (<= tla_d__13__13 (- tla_b__4__4 1))
                              true
                              (= (select tla_Q__9__9 tla_a__14__14) true)
                              true
                              (= (select Value tla_v__15__15) true))
                         (= (select votes__dom tla_a__14__14) true)))
                   (forall ((tla_a__12__12 Int)
                            (tla_c__11__11 Int)
                            (tla_Q__9__9 (Array Int Bool))
                            (tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and true
                              (= (select Acceptor tla_a__3__3) true)
                              (and true (>= tla_b__4__4 0))
                              true
                              (= (select Value tla_v__5__5) true)
                              (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
                              (forall ((tla_vt__6__6 |tla_dt1|))
                                (=> (and true
                                         (= (select (select votes__map
                                                            tla_a__3__3)
                                                    tla_vt__6__6)
                                            true))
                                    (not (= (tla_dt1_1_val tla_vt__6__6)
                                            tla_b__4__4))))
                              (forall ((tla_c__7__7 Int))
                                (=> (and true
                                         (= (select Acceptor tla_c__7__7) true)
                                         (not (= tla_c__7__7 tla_a__3__3)))
                                    (forall ((tla_vt__8__8 |tla_dt1|))
                                      (=> (and true
                                               (= (select (select votes__map
                                                                  tla_c__7__7)
                                                          tla_vt__8__8)
                                                  true))
                                          (=> (= (tla_dt1_1_val tla_vt__8__8)
                                                 tla_b__4__4)
                                              (= (tla_dt1_2_val tla_vt__8__8)
                                                 tla_v__5__5))))))
                              true
                              (= (select Quorum tla_Q__9__9) true)
                              (forall ((tla_a__10__10 Int))
                                (=> (and true
                                         (= (select tla_Q__9__9 tla_a__10__10)
                                            true))
                                    (>= (select maxBal__map tla_a__10__10)
                                        tla_b__4__4)))
                              (and true
                                   (<= (- 1) tla_c__11__11)
                                   (<= tla_c__11__11 (- tla_b__4__4 1)))
                              (not (= tla_c__11__11 (- 1)))
                              true
                              (= (select tla_Q__9__9 tla_a__12__12) true))
                         (= (select votes__dom tla_a__12__12) true)))
                   (forall ((tla_a__10__10 Int)
                            (tla_Q__9__9 (Array Int Bool))
                            (tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and true
                              (= (select Acceptor tla_a__3__3) true)
                              (and true (>= tla_b__4__4 0))
                              true
                              (= (select Value tla_v__5__5) true)
                              (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
                              (forall ((tla_vt__6__6 |tla_dt1|))
                                (=> (and true
                                         (= (select (select votes__map
                                                            tla_a__3__3)
                                                    tla_vt__6__6)
                                            true))
                                    (not (= (tla_dt1_1_val tla_vt__6__6)
                                            tla_b__4__4))))
                              (forall ((tla_c__7__7 Int))
                                (=> (and true
                                         (= (select Acceptor tla_c__7__7) true)
                                         (not (= tla_c__7__7 tla_a__3__3)))
                                    (forall ((tla_vt__8__8 |tla_dt1|))
                                      (=> (and true
                                               (= (select (select votes__map
                                                                  tla_c__7__7)
                                                          tla_vt__8__8)
                                                  true))
                                          (=> (= (tla_dt1_1_val tla_vt__8__8)
                                                 tla_b__4__4)
                                              (= (tla_dt1_2_val tla_vt__8__8)
                                                 tla_v__5__5))))))
                              true
                              (= (select Quorum tla_Q__9__9) true)
                              true
                              (= (select tla_Q__9__9 tla_a__10__10) true))
                         (= (select maxBal__dom tla_a__10__10) true)))
                   (forall ((tla_c__7__7 Int)
                            (tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and true
                              (= (select Acceptor tla_a__3__3) true)
                              (and true (>= tla_b__4__4 0))
                              (and true (= (select Value tla_v__5__5) true))
                              (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
                              (forall ((tla_vt__6__6 |tla_dt1|))
                                (=> (and true
                                         (= (select (select votes__map
                                                            tla_a__3__3)
                                                    tla_vt__6__6)
                                            true))
                                    (not (= (tla_dt1_1_val tla_vt__6__6)
                                            tla_b__4__4))))
                              true
                              (= (select Acceptor tla_c__7__7) true)
                              (not (= tla_c__7__7 tla_a__3__3)))
                         (= (select votes__dom tla_c__7__7) true)))
                   (forall ((tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and (and true
                                   (= (select Acceptor tla_a__3__3) true)
                                   (and true (>= tla_b__4__4 0))
                                   true
                                   (= (select Value tla_v__5__5) true))
                              (<= (select maxBal__map tla_a__3__3) tla_b__4__4))
                         (= (select votes__dom tla_a__3__3) true)))
                   (forall ((tla_v__5__5 Int)
                            (tla_b__4__4 Int)
                            (tla_a__3__3 Int))
                     (=> (and true
                              (= (select Acceptor tla_a__3__3) true)
                              (and true (>= tla_b__4__4 0))
                              true
                              (= (select Value tla_v__5__5) true))
                         (= (select maxBal__dom tla_a__3__3) true)))
                   (forall ((tla_b__4__2 Int) (tla_a__3__1 Int))
                     (=> (and (and true (= (select Acceptor tla_a__3__1) true))
                              (and true (>= tla_b__4__2 0)))
                         (= (select maxBal__dom tla_a__3__1) true)))
                   (Inv Acceptor
                        Value
                        Quorum
                        maxBal__dom
                        maxBal__map
                        votes__dom
                        votes__map)
                   (forall ((tla_a__3__1 Int) (tla_b__4__2 Int))
                     (=> (and true
                              (= (select Acceptor tla_a__3__1) true)
                              true
                              (>= tla_b__4__2 0)
                              (> tla_b__4__2 (select maxBal__map tla_a__3__1)))
                         (Inv Acceptor
                              Value
                              Quorum
                              maxBal__dom
                              (ite (select maxBal__dom tla_a__3__1)
                                   (store maxBal__map tla_a__3__1 tla_b__4__2)
                                   maxBal__map)
                              votes__dom
                              votes__map)))
                   (forall ((tla_a__3__3 Int)
                            (tla_b__4__4 Int)
                            (tla_v__5__5 Int))
                     (=> (and (and true (= (select Acceptor tla_a__3__3) true))
                              (and true (>= tla_b__4__4 0))
                              (and true (= (select Value tla_v__5__5) true))
                              (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
                              (forall ((tla_vt__6__6 |tla_dt1|))
                                (=> (and true
                                         (= (select (select votes__map
                                                            tla_a__3__3)
                                                    tla_vt__6__6)
                                            true))
                                    (not (= (tla_dt1_1_val tla_vt__6__6)
                                            tla_b__4__4))))
                              (forall ((tla_c__7__7 Int))
                                (=> (and true
                                         (= (select Acceptor tla_c__7__7) true)
                                         (not (= tla_c__7__7 tla_a__3__3)))
                                    (forall ((tla_vt__8__8 |tla_dt1|))
                                      (=> (and true
                                               (= (select (select votes__map
                                                                  tla_c__7__7)
                                                          tla_vt__8__8)
                                                  true))
                                          (=> (= (tla_dt1_1_val tla_vt__8__8)
                                                 tla_b__4__4)
                                              (= (tla_dt1_2_val tla_vt__8__8)
                                                 tla_v__5__5))))))
                              (exists ((tla_Q__9__9 (Array Int Bool)))
                                (and (and true
                                            (= (select Quorum tla_Q__9__9) true))
                                       (forall ((tla_a__10__10 Int))
                                             (=> (and true
                                                      (= (select tla_Q__9__9
                                                                 tla_a__10__10)
                                                         true))
                                                 (>= (select maxBal__map
                                                             tla_a__10__10)
                                                     tla_b__4__4)))
                                       (exists ((tla_c__11__11 Int))
                                         (and (and true
                                                     (<= (- 1) tla_c__11__11)
                                                     (<= tla_c__11__11
                                                         (- tla_b__4__4 1)))
                                                (=> (not (= tla_c__11__11 (- 1)))
                                                    (exists ((tla_a__12__12 Int))
                                                      (and (and true
                                                                (= (select tla_Q__9__9
                                                                           tla_a__12__12)
                                                                   true))
                                                           (= (select (select votes__map
                                                                              tla_a__12__12)
                                                                      (tla_dt1_mk tla_c__11__11
                                                                                  tla_v__5__5))
                                                              true))))
                                                (forall ((tla_d__13__13 Int))
                                                      (=> (and true
                                                               (<= (+ tla_c__11__11
                                                                      1)
                                                                   tla_d__13__13)
                                                               (<= tla_d__13__13
                                                                   (- tla_b__4__4
                                                                      1)))
                                                          (forall ((tla_a__14__14 Int))
                                                            (=> (and true
                                                                     (= (select tla_Q__9__9
                                                                                tla_a__14__14)
                                                                        true))
                                                                (forall ((tla_v__15__15 Int))
                                                                  (=> (and true
                                                                           (= (select Value
                                                                                      tla_v__15__15)
                                                                              true))
                                                                      (not (= (select (select votes__map
                                                                                              tla_a__14__14)
                                                                                      (tla_dt1_mk tla_d__13__13
                                                                                                  tla_v__15__15))
                                                                              true)))))))))))))
                         (Inv Acceptor
                              Value
                              Quorum
                              maxBal__dom
                              (ite (select maxBal__dom tla_a__3__3)
                                   (store maxBal__map tla_a__3__3 tla_b__4__4)
                                   maxBal__map)
                              votes__dom
                              (ite (select votes__dom tla_a__3__3)
                                   (store votes__map
                                          tla_a__3__3
                                          (store (select votes__map tla_a__3__3)
                                                 (tla_dt1_mk tla_b__4__4
                                                             tla_v__5__5)
                                                 true))
                                   votes__map))))))))))
(set-info :candidates (Inv ((Acceptor (Array Int Bool)) (Value (Array Int Bool)) (Quorum (Array (Array Int Bool) Bool)) (maxBal__dom (Array Int Bool)) (maxBal__map (Array Int Int)) (votes__dom (Array Int Bool)) (votes__map (Array Int (Array |tla_dt1| Bool)))) ((forall ((tla_v__5__5 Int) (tla_b__4__4 Int) (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true)
           (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
           (forall ((tla_vt__6__6 |tla_dt1|))
             (=> (and true
                      (= (select (select votes__map tla_a__3__3) tla_vt__6__6)
                         true))
                 (not (= (tla_dt1_1_val tla_vt__6__6) tla_b__4__4))))
           (forall ((tla_c__7__7 Int))
             (=> (and true
                      (= (select Acceptor tla_c__7__7) true)
                      (not (= tla_c__7__7 tla_a__3__3)))
                 (forall ((tla_vt__8__8 |tla_dt1|))
                   (=> (and true
                            (= (select (select votes__map tla_c__7__7)
                                       tla_vt__8__8)
                               true))
                       (=> (= (tla_dt1_1_val tla_vt__8__8) tla_b__4__4)
                           (= (tla_dt1_2_val tla_vt__8__8) tla_v__5__5))))))
           (exists ((tla_Q__9__9 (Array Int Bool)))
             (and true
                  (= (select Quorum tla_Q__9__9) true)
                  (forall ((tla_a__10__10 Int))
                    (=> (and true (= (select tla_Q__9__9 tla_a__10__10) true))
                        (>= (select maxBal__map tla_a__10__10) tla_b__4__4)))
                  (exists ((tla_c__11__11 Int))
                    (and true
                         (<= (- 1) tla_c__11__11)
                         (<= tla_c__11__11 (- tla_b__4__4 1))
                         (=> (not (= tla_c__11__11 (- 1)))
                             (exists ((tla_a__12__12 Int))
                               (and true
                                    (= (select tla_Q__9__9 tla_a__12__12) true)
                                    (= (select (select votes__map tla_a__12__12)
                                               (tla_dt1_mk tla_c__11__11
                                                           tla_v__5__5))
                                       true))))
                         (forall ((tla_d__13__13 Int))
                           (=> (and true
                                    (<= (+ tla_c__11__11 1) tla_d__13__13)
                                    (<= tla_d__13__13 (- tla_b__4__4 1)))
                               (forall ((tla_a__14__14 Int))
                                 (=> (and true
                                          (= (select tla_Q__9__9 tla_a__14__14)
                                             true))
                                     (forall ((tla_v__15__15 Int))
                                       (=> (and true
                                                (= (select Value tla_v__15__15)
                                                   true))
                                           (not (= (select (select votes__map
                                                                   tla_a__14__14)
                                                           (tla_dt1_mk tla_d__13__13
                                                                       tla_v__15__15))
                                                   true)))))))))))))
      (= (select votes__dom tla_a__3__3) true))) (forall ((tla_v__15__15 Int)
         (tla_a__14__14 Int)
         (tla_d__13__13 Int)
         (tla_c__11__11 Int)
         (tla_Q__9__9 (Array Int Bool))
         (tla_v__5__5 Int)
         (tla_b__4__4 Int)
         (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true)
           (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
           (forall ((tla_vt__6__6 |tla_dt1|))
             (=> (and true
                      (= (select (select votes__map tla_a__3__3) tla_vt__6__6)
                         true))
                 (not (= (tla_dt1_1_val tla_vt__6__6) tla_b__4__4))))
           (forall ((tla_c__7__7 Int))
             (=> (and true
                      (= (select Acceptor tla_c__7__7) true)
                      (not (= tla_c__7__7 tla_a__3__3)))
                 (forall ((tla_vt__8__8 |tla_dt1|))
                   (=> (and true
                            (= (select (select votes__map tla_c__7__7)
                                       tla_vt__8__8)
                               true))
                       (=> (= (tla_dt1_1_val tla_vt__8__8) tla_b__4__4)
                           (= (tla_dt1_2_val tla_vt__8__8) tla_v__5__5))))))
           true
           (= (select Quorum tla_Q__9__9) true)
           (forall ((tla_a__10__10 Int))
             (=> (and true (= (select tla_Q__9__9 tla_a__10__10) true))
                 (>= (select maxBal__map tla_a__10__10) tla_b__4__4)))
           true
           (<= (- 1) tla_c__11__11)
           (<= tla_c__11__11 (- tla_b__4__4 1))
           (=> (not (= tla_c__11__11 (- 1)))
               (exists ((tla_a__12__12 Int))
                 (and (and true (= (select tla_Q__9__9 tla_a__12__12) true))
                      (= (select (select votes__map tla_a__12__12)
                                 (tla_dt1_mk tla_c__11__11 tla_v__5__5))
                         true))))
           true
           (<= (+ tla_c__11__11 1) tla_d__13__13)
           (<= tla_d__13__13 (- tla_b__4__4 1))
           true
           (= (select tla_Q__9__9 tla_a__14__14) true)
           true
           (= (select Value tla_v__15__15) true))
      (= (select votes__dom tla_a__14__14) true))) (forall ((tla_a__12__12 Int)
         (tla_c__11__11 Int)
         (tla_Q__9__9 (Array Int Bool))
         (tla_v__5__5 Int)
         (tla_b__4__4 Int)
         (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true)
           (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
           (forall ((tla_vt__6__6 |tla_dt1|))
             (=> (and true
                      (= (select (select votes__map tla_a__3__3) tla_vt__6__6)
                         true))
                 (not (= (tla_dt1_1_val tla_vt__6__6) tla_b__4__4))))
           (forall ((tla_c__7__7 Int))
             (=> (and true
                      (= (select Acceptor tla_c__7__7) true)
                      (not (= tla_c__7__7 tla_a__3__3)))
                 (forall ((tla_vt__8__8 |tla_dt1|))
                   (=> (and true
                            (= (select (select votes__map tla_c__7__7)
                                       tla_vt__8__8)
                               true))
                       (=> (= (tla_dt1_1_val tla_vt__8__8) tla_b__4__4)
                           (= (tla_dt1_2_val tla_vt__8__8) tla_v__5__5))))))
           true
           (= (select Quorum tla_Q__9__9) true)
           (forall ((tla_a__10__10 Int))
             (=> (and true (= (select tla_Q__9__9 tla_a__10__10) true))
                 (>= (select maxBal__map tla_a__10__10) tla_b__4__4)))
           true
           (<= (- 1) tla_c__11__11)
           (<= tla_c__11__11 (- tla_b__4__4 1))
           (not (= tla_c__11__11 (- 1)))
           true
           (= (select tla_Q__9__9 tla_a__12__12) true))
      (= (select votes__dom tla_a__12__12) true))) (forall ((tla_a__10__10 Int)
         (tla_Q__9__9 (Array Int Bool))
         (tla_v__5__5 Int)
         (tla_b__4__4 Int)
         (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true)
           (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
           (forall ((tla_vt__6__6 |tla_dt1|))
             (=> (and true
                      (= (select (select votes__map tla_a__3__3) tla_vt__6__6)
                         true))
                 (not (= (tla_dt1_1_val tla_vt__6__6) tla_b__4__4))))
           (forall ((tla_c__7__7 Int))
             (=> (and true
                      (= (select Acceptor tla_c__7__7) true)
                      (not (= tla_c__7__7 tla_a__3__3)))
                 (forall ((tla_vt__8__8 |tla_dt1|))
                   (=> (and true
                            (= (select (select votes__map tla_c__7__7)
                                       tla_vt__8__8)
                               true))
                       (=> (= (tla_dt1_1_val tla_vt__8__8) tla_b__4__4)
                           (= (tla_dt1_2_val tla_vt__8__8) tla_v__5__5))))))
           true
           (= (select Quorum tla_Q__9__9) true)
           true
           (= (select tla_Q__9__9 tla_a__10__10) true))
      (= (select maxBal__dom tla_a__10__10) true))) (forall ((tla_c__7__7 Int)
         (tla_v__5__5 Int)
         (tla_b__4__4 Int)
         (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true)
           (<= (select maxBal__map tla_a__3__3) tla_b__4__4)
           (forall ((tla_vt__6__6 |tla_dt1|))
             (=> (and true
                      (= (select (select votes__map tla_a__3__3) tla_vt__6__6)
                         true))
                 (not (= (tla_dt1_1_val tla_vt__6__6) tla_b__4__4))))
           true
           (= (select Acceptor tla_c__7__7) true)
           (not (= tla_c__7__7 tla_a__3__3)))
      (= (select votes__dom tla_c__7__7) true))) (forall ((tla_v__5__5 Int) (tla_b__4__4 Int) (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true)
           (<= (select maxBal__map tla_a__3__3) tla_b__4__4))
      (= (select votes__dom tla_a__3__3) true))) (forall ((tla_v__5__5 Int) (tla_b__4__4 Int) (tla_a__3__3 Int))
  (=> (and true
           (= (select Acceptor tla_a__3__3) true)
           true
           (>= tla_b__4__4 0)
           true
           (= (select Value tla_v__5__5) true))
      (= (select maxBal__dom tla_a__3__3) true))) (forall ((tla_b__4__2 Int) (tla_a__3__1 Int))
  (=> (and true (= (select Acceptor tla_a__3__1) true) true (>= tla_b__4__2 0))
      (= (select maxBal__dom tla_a__3__1) true))))))
(check-sat)
