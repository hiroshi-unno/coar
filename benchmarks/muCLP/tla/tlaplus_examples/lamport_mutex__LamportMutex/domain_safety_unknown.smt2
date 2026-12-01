; The problem "domain safety" of the TLA+ specification benchmarks/TLA/tlaplus-examples/lamport_mutex__LamportMutex/LamportMutex.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_fn3| 0)) (((tla_fn3_mk (tla_fn3_dom_val (Array Int Bool)) (tla_fn3_map_val (Array Int Int))))))
(declare-datatypes ((|tla_dt1| 0)) (((tla_dt1_mk (tla_dt1_clock_val Int) (tla_dt1_type_val Int)))))
(declare-datatypes ((|tla_sq1| 0)) (((tla_sq1_mk (tla_sq1_len_val Int) (tla_sq1_map_val (Array Int |tla_dt1|))))))
(declare-datatypes ((|tla_fn2| 0)) (((tla_fn2_mk (tla_fn2_dom_val (Array Int Bool)) (tla_fn2_map_val (Array Int |tla_sq1|))))))
(declare-fun Inv
             (Int
              Int
              (Array Int Bool)
              (Array Int |tla_fn2|)
              (Array Int Bool)
              (Array Int |tla_fn3|)
              (Array Int Bool)
              (Array Int Bool)
              (Array Int (Array Int Bool))
              (Array Int Bool)
              (Array Int Int))
             Bool)
(declare-fun nu () Bool)
(assert (forall ((N Int) (maxClock Int))
  (=> (and (>= N 0) (>= maxClock 0))
      (=> true
          (Inv N
               maxClock
               (lambda ((tla_z__21 Int))
                 (and (<= 1 tla_z__21) (<= tla_z__21 N)))
               (lambda ((tla_p__5__20 Int))
                 (ite (select (lambda ((tla_z__21 Int))
                                (and (<= 1 tla_z__21) (<= tla_z__21 N)))
                              tla_p__5__20)
                      (tla_fn2_mk (lambda ((tla_z__23 Int))
                                    (and (<= 1 tla_z__23) (<= tla_z__23 N)))
                                  (lambda ((tla_q__6__22 Int))
                                    (ite (select (lambda ((tla_z__23 Int))
                                                   (and (<= 1 tla_z__23)
                                                        (<= tla_z__23 N)))
                                                 tla_q__6__22)
                                         (tla_sq1_mk 0
                                                     ((as const
                                                          (Array Int
                                                                 |tla_dt1|))
                                                       (tla_dt1_mk 0 0)))
                                         (tla_sq1_mk 0
                                                     ((as const
                                                          (Array Int
                                                                 |tla_dt1|))
                                                       (tla_dt1_mk 0 0))))))
                      (tla_fn2_mk ((as const (Array Int Bool)) false)
                                  ((as const
                                       (Array Int
                                              |tla_sq1|))
                                    (tla_sq1_mk 0
                                                ((as const
                                                     (Array Int
                                                            |tla_dt1|))
                                                  (tla_dt1_mk 0 0)))))))
               (lambda ((tla_z__25 Int))
                 (and (<= 1 tla_z__25) (<= tla_z__25 N)))
               (lambda ((tla_p__2__24 Int))
                 (ite (select (lambda ((tla_z__25 Int))
                                (and (<= 1 tla_z__25) (<= tla_z__25 N)))
                              tla_p__2__24)
                      (tla_fn3_mk (lambda ((tla_z__27 Int))
                                    (and (<= 1 tla_z__27) (<= tla_z__27 N)))
                                  (lambda ((tla_q__3__26 Int))
                                    (ite (select (lambda ((tla_z__27 Int))
                                                   (and (<= 1 tla_z__27)
                                                        (<= tla_z__27 N)))
                                                 tla_q__3__26)
                                         0
                                         0)))
                      (tla_fn3_mk ((as const (Array Int Bool)) false)
                                  ((as const (Array Int Int)) 0))))
               ((as const (Array Int Bool)) false)
               (lambda ((tla_z__29 Int))
                 (and (<= 1 tla_z__29) (<= tla_z__29 N)))
               (lambda ((tla_p__4__28 Int))
                 (ite (select (lambda ((tla_z__29 Int))
                                (and (<= 1 tla_z__29) (<= tla_z__29 N)))
                              tla_p__4__28)
                      ((as const (Array Int Bool)) false)
                      ((as const (Array Int Bool)) false)))
               (lambda ((tla_z__31 Int))
                 (and (<= 1 tla_z__31) (<= tla_z__31 N)))
               (lambda ((tla_p__1__30 Int))
                 (ite (select (lambda ((tla_z__31 Int))
                                (and (<= 1 tla_z__31) (<= tla_z__31 N)))
                              tla_p__1__30)
                      1
                      0)))))))
(assert (and nu
     (forall ((N Int)
              (maxClock Int)
              (network__dom (Array Int Bool))
              (network__map (Array Int
                                   |tla_fn2|))
              (req__dom (Array Int Bool))
              (req__map (Array Int |tla_fn3|))
              (crit (Array Int Bool))
              (ack__dom (Array Int Bool))
              (ack__map (Array Int (Array Int Bool)))
              (clock__dom (Array Int Bool))
              (clock__map (Array Int Int)))
       (= (Inv N
                 maxClock
                 network__dom
                 network__map
                 req__dom
                 req__map
                 crit
                 ack__dom
                 ack__map
                 clock__dom
                 clock__map)
            (=> (and (>= N 0) (>= maxClock 0))
                (and (forall ((tla_q__35 Int) (tla_p__34 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__34) (<= tla_p__34 N)))
                                (and true
                                     (and (<= 1 tla_q__35) (<= tla_q__35 N))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_p__34))
                                      tla_q__35)
                              true)))
                     (forall ((tla_q__35 Int) (tla_p__34 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__34) (<= tla_p__34 N)))
                                (and true
                                     (and (<= 1 tla_q__35) (<= tla_q__35 N))))
                           (= (select network__dom tla_p__34) true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__17)
                                                    (<= tla_p__8__17 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__18)
                                                    (<= tla_q__9__18 N))
                                               (not (= tla_q__9__18
                                                       tla_p__8__17))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__18))
                                                     tla_p__8__17)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__18))
                                                                                      tla_p__8__17))
                                                             1))
                                   1))
                           (= (select req__dom tla_p__8__17) true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__17)
                                                    (<= tla_p__8__17 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__18)
                                                    (<= tla_q__9__18 N))
                                               (not (= tla_q__9__18
                                                       tla_p__8__17))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__18))
                                                     tla_p__8__17)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__18))
                                                                                      tla_p__8__17))
                                                             1))
                                   1))
                           (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                 tla_q__9__18))
                                                        tla_p__8__17))
                               1)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__17)
                                                    (<= tla_p__8__17 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__18)
                                                    (<= tla_q__9__18 N))
                                               (not (= tla_q__9__18
                                                       tla_p__8__17))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__18))
                                                     tla_p__8__17)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__18))
                                                                                      tla_p__8__17))
                                                             1))
                                   1))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__18))
                                      tla_p__8__17)
                              true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__17)
                                                 (<= tla_p__8__17 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__18)
                                                 (<= tla_q__9__18 N))
                                            (not (= tla_q__9__18 tla_p__8__17))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__18))
                                                  tla_p__8__17)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__18))
                                                                                   tla_p__8__17))
                                                          1))
                                1))
                        (= (select network__dom tla_q__9__18) true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__17)
                                                 (<= tla_p__8__17 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__18)
                                                 (<= tla_q__9__18 N))
                                            (not (= tla_q__9__18 tla_p__8__17))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__18))
                                                  tla_p__8__17)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__18))
                                                                                   tla_p__8__17))
                                                          1))
                                1))
                        (= (select network__dom tla_q__9__18) true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__17)
                                               (<= tla_p__8__17 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__18)
                                               (<= tla_q__9__18 N))
                                          (not (= tla_q__9__18 tla_p__8__17))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__18))
                                                tla_p__8__17)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                 tla_q__9__18))
                                                        tla_p__8__17))
                               1)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__17)
                                               (<= tla_p__8__17 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__18)
                                               (<= tla_q__9__18 N))
                                          (not (= tla_q__9__18 tla_p__8__17))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__18))
                                                tla_p__8__17)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__18))
                                      tla_p__8__17)
                              true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__17)
                                               (<= tla_p__8__17 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__18)
                                               (<= tla_q__9__18 N))
                                          (not (= tla_q__9__18 tla_p__8__17))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__18))
                                                tla_p__8__17)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (= (select network__dom tla_q__9__18) true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__8__17)
                                          (<= tla_p__8__17 N)))
                                (and true
                                     (and (<= 1 tla_q__9__18)
                                          (<= tla_q__9__18 N))
                                     (not (= tla_q__9__18 tla_p__8__17))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__18))
                                      tla_p__8__17)
                              true)))
                     (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__8__17)
                                          (<= tla_p__8__17 N)))
                                (and true
                                     (and (<= 1 tla_q__9__18)
                                          (<= tla_q__9__18 N))
                                     (not (= tla_q__9__18 tla_p__8__17))))
                           (= (select network__dom tla_q__9__18) true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__14)
                                                    (<= tla_p__8__14 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__15)
                                                    (<= tla_q__9__15 N))
                                               (not (= tla_q__9__15
                                                       tla_p__8__14))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__15))
                                                     tla_p__8__14)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__15))
                                                                                      tla_p__8__14))
                                                             1))
                                   2))
                           (= (select ack__dom tla_p__8__14) true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__14)
                                                    (<= tla_p__8__14 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__15)
                                                    (<= tla_q__9__15 N))
                                               (not (= tla_q__9__15
                                                       tla_p__8__14))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__15))
                                                     tla_p__8__14)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__15))
                                                                                      tla_p__8__14))
                                                             1))
                                   2))
                           (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                 tla_q__9__15))
                                                        tla_p__8__14))
                               1)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__14)
                                                    (<= tla_p__8__14 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__15)
                                                    (<= tla_q__9__15 N))
                                               (not (= tla_q__9__15
                                                       tla_p__8__14))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__15))
                                                     tla_p__8__14)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__15))
                                                                                      tla_p__8__14))
                                                             1))
                                   2))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__15))
                                      tla_p__8__14)
                              true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__14)
                                                 (<= tla_p__8__14 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__15)
                                                 (<= tla_q__9__15 N))
                                            (not (= tla_q__9__15 tla_p__8__14))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__15))
                                                  tla_p__8__14)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__15))
                                                                                   tla_p__8__14))
                                                          1))
                                2))
                        (= (select network__dom tla_q__9__15) true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__14)
                                                 (<= tla_p__8__14 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__15)
                                                 (<= tla_q__9__15 N))
                                            (not (= tla_q__9__15 tla_p__8__14))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__15))
                                                  tla_p__8__14)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__15))
                                                                                   tla_p__8__14))
                                                          1))
                                2))
                        (= (select network__dom tla_q__9__15) true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__14)
                                               (<= tla_p__8__14 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__15)
                                               (<= tla_q__9__15 N))
                                          (not (= tla_q__9__15 tla_p__8__14))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__15))
                                                tla_p__8__14)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                 tla_q__9__15))
                                                        tla_p__8__14))
                               1)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__14)
                                               (<= tla_p__8__14 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__15)
                                               (<= tla_q__9__15 N))
                                          (not (= tla_q__9__15 tla_p__8__14))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__15))
                                                tla_p__8__14)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__15))
                                      tla_p__8__14)
                              true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__14)
                                               (<= tla_p__8__14 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__15)
                                               (<= tla_q__9__15 N))
                                          (not (= tla_q__9__15 tla_p__8__14))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__15))
                                                tla_p__8__14)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (= (select network__dom tla_q__9__15) true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__8__14)
                                          (<= tla_p__8__14 N)))
                                (and true
                                     (and (<= 1 tla_q__9__15)
                                          (<= tla_q__9__15 N))
                                     (not (= tla_q__9__15 tla_p__8__14))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__15))
                                      tla_p__8__14)
                              true)))
                     (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__8__14)
                                          (<= tla_p__8__14 N)))
                                (and true
                                     (and (<= 1 tla_q__9__15)
                                          (<= tla_q__9__15 N))
                                     (not (= tla_q__9__15 tla_p__8__14))))
                           (= (select network__dom tla_q__9__15) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and (and true
                                                    (and (<= 1 tla_p__8__10)
                                                         (<= tla_p__8__10 N)))
                                               (and true
                                                    (and (<= 1 tla_q__9__11)
                                                         (<= tla_q__9__11 N))
                                                    (not (= tla_q__9__11
                                                            tla_p__8__10))))
                                          (not (= (select (tla_fn2_map_val (select network__map
                                                                                   tla_q__9__11))
                                                          tla_p__8__10)
                                                  (tla_sq1_mk 0
                                                              ((as const
                                                                   (Array Int
                                                                          |tla_dt1|))
                                                                (tla_dt1_mk 0 0))))))
                                     (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                    tla_q__9__11))
                                                                                           tla_p__8__10))
                                                                  1))
                                        0))
                                (not (> (tla_dt1_clock_val
                                          (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                    tla_q__9__11))
                                                                           tla_p__8__10))
                                                  1))
                                        (select clock__map tla_p__8__10))))
                           (= (select clock__dom tla_p__8__10) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and (and true
                                                    (and (<= 1 tla_p__8__10)
                                                         (<= tla_p__8__10 N)))
                                               (and true
                                                    (and (<= 1 tla_q__9__11)
                                                         (<= tla_q__9__11 N))
                                                    (not (= tla_q__9__11
                                                            tla_p__8__10))))
                                          (not (= (select (tla_fn2_map_val (select network__map
                                                                                   tla_q__9__11))
                                                          tla_p__8__10)
                                                  (tla_sq1_mk 0
                                                              ((as const
                                                                   (Array Int
                                                                          |tla_dt1|))
                                                                (tla_dt1_mk 0 0))))))
                                     (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                    tla_q__9__11))
                                                                                           tla_p__8__10))
                                                                  1))
                                        0))
                                (> (tla_dt1_clock_val
                                     (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                               tla_q__9__11))
                                                                      tla_p__8__10))
                                             1))
                                   (select clock__map tla_p__8__10)))
                           (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                 tla_q__9__11))
                                                        tla_p__8__10))
                               1)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and (and true
                                                    (and (<= 1 tla_p__8__10)
                                                         (<= tla_p__8__10 N)))
                                               (and true
                                                    (and (<= 1 tla_q__9__11)
                                                         (<= tla_q__9__11 N))
                                                    (not (= tla_q__9__11
                                                            tla_p__8__10))))
                                          (not (= (select (tla_fn2_map_val (select network__map
                                                                                   tla_q__9__11))
                                                          tla_p__8__10)
                                                  (tla_sq1_mk 0
                                                              ((as const
                                                                   (Array Int
                                                                          |tla_dt1|))
                                                                (tla_dt1_mk 0 0))))))
                                     (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                    tla_q__9__11))
                                                                                           tla_p__8__10))
                                                                  1))
                                        0))
                                (> (tla_dt1_clock_val
                                     (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                               tla_q__9__11))
                                                                      tla_p__8__10))
                                             1))
                                   (select clock__map tla_p__8__10)))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__11))
                                      tla_p__8__10)
                              true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and (and true
                                                    (and (<= 1 tla_p__8__10)
                                                         (<= tla_p__8__10 N)))
                                               (and true
                                                    (and (<= 1 tla_q__9__11)
                                                         (<= tla_q__9__11 N))
                                                    (not (= tla_q__9__11
                                                            tla_p__8__10))))
                                          (not (= (select (tla_fn2_map_val (select network__map
                                                                                   tla_q__9__11))
                                                          tla_p__8__10)
                                                  (tla_sq1_mk 0
                                                              ((as const
                                                                   (Array Int
                                                                          |tla_dt1|))
                                                                (tla_dt1_mk 0 0))))))
                                     (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                    tla_q__9__11))
                                                                                           tla_p__8__10))
                                                                  1))
                                        0))
                                (> (tla_dt1_clock_val
                                     (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                               tla_q__9__11))
                                                                      tla_p__8__10))
                                             1))
                                   (select clock__map tla_p__8__10)))
                           (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10))
                            1)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select (tla_fn2_dom_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10)
                           true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__10)
                                                    (<= tla_p__8__10 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__11)
                                                    (<= tla_q__9__11 N))
                                               (not (= tla_q__9__11
                                                       tla_p__8__10))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__11))
                                                                                      tla_p__8__10))
                                                             1))
                                   0))
                           (= (select clock__dom tla_p__8__10) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10))
                            1)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select (tla_fn2_dom_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10)
                           true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__10)
                                                    (<= tla_p__8__10 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__11)
                                                    (<= tla_q__9__11 N))
                                               (not (= tla_q__9__11
                                                       tla_p__8__10))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__11))
                                                                                      tla_p__8__10))
                                                             1))
                                   0))
                           (= (select req__dom tla_p__8__10) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and (and true
                                               (and (<= 1 tla_p__8__10)
                                                    (<= tla_p__8__10 N)))
                                          (and true
                                               (and (<= 1 tla_q__9__11)
                                                    (<= tla_q__9__11 N))
                                               (not (= tla_q__9__11
                                                       tla_p__8__10))))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__11))
                                                                                      tla_p__8__10))
                                                             1))
                                   0))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_p__8__10))
                                      tla_q__9__11)
                              true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_p__8__10) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_p__8__10) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10))
                            1)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select (tla_fn2_dom_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10)
                           true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10))
                            1)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select (tla_fn2_dom_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10)
                           true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                    (=> (and (and (and (and true
                                            (and (<= 1 tla_p__8__10)
                                                 (<= tla_p__8__10 N)))
                                       (and true
                                            (and (<= 1 tla_q__9__11)
                                                 (<= tla_q__9__11 N))
                                            (not (= tla_q__9__11 tla_p__8__10))))
                                  (not (= (select (tla_fn2_map_val (select network__map
                                                                           tla_q__9__11))
                                                  tla_p__8__10)
                                          (tla_sq1_mk 0
                                                      ((as const
                                                           (Array Int
                                                                  |tla_dt1|))
                                                        (tla_dt1_mk 0 0))))))
                             (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                            tla_q__9__11))
                                                                                   tla_p__8__10))
                                                          1))
                                0))
                        (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__10)
                                               (<= tla_p__8__10 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__11)
                                               (<= tla_q__9__11 N))
                                          (not (= tla_q__9__11 tla_p__8__10))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__11))
                                                tla_p__8__10)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                 tla_q__9__11))
                                                        tla_p__8__10))
                               1)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__10)
                                               (<= tla_p__8__10 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__11)
                                               (<= tla_q__9__11 N))
                                          (not (= tla_q__9__11 tla_p__8__10))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__11))
                                                tla_p__8__10)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__11))
                                      tla_p__8__10)
                              true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__10)
                                               (<= tla_p__8__10 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__11)
                                               (<= tla_q__9__11 N))
                                          (not (= tla_q__9__11 tla_p__8__10))))
                                (not (= (select (tla_fn2_map_val (select network__map
                                                                         tla_q__9__11))
                                                tla_p__8__10)
                                        (tla_sq1_mk 0
                                                    ((as const
                                                         (Array Int
                                                                |tla_dt1|))
                                                      (tla_dt1_mk 0 0))))))
                           (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__8__10)
                                          (<= tla_p__8__10 N)))
                                (and true
                                     (and (<= 1 tla_q__9__11)
                                          (<= tla_q__9__11 N))
                                     (not (= tla_q__9__11 tla_p__8__10))))
                           (= (select (tla_fn2_dom_val (select network__map
                                                               tla_q__9__11))
                                      tla_p__8__10)
                              true)))
                     (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__8__10)
                                          (<= tla_p__8__10 N)))
                                (and true
                                     (and (<= 1 tla_q__9__11)
                                          (<= tla_q__9__11 N))
                                     (not (= tla_q__9__11 tla_p__8__10))))
                           (= (select network__dom tla_q__9__11) true)))
                     (forall ((tla_p__7__7 Int))
                       (=> (and (and true (<= 1 tla_p__7__7) (<= tla_p__7__7 N))
                                (= (select crit tla_p__7__7) true))
                           (= (select req__dom tla_p__7__7) true)))
                     (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__7)
                                                 (<= tla_p__7__7 N)))
                                       (= (select crit tla_p__7__7) true)
                                       (= (select (lambda ((tla_z__9 Int))
                                    (and (<= 1 tla_z__9) (<= tla_z__9 N))) tla_r__12__8) true))
                                  (not (= tla_p__7__7 tla_r__12__8)))
                             (= (select (tla_fn2_dom_val (select network__map
                                                                 tla_p__7__7))
                                        tla_r__12__8)
                                true)))
                     (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__7)
                                                 (<= tla_p__7__7 N)))
                                       (= (select crit tla_p__7__7) true)
                                       (= (select (lambda ((tla_z__9 Int))
                                    (and (<= 1 tla_z__9) (<= tla_z__9 N))) tla_r__12__8) true))
                                  (not (= tla_p__7__7 tla_r__12__8)))
                             (= (select network__dom tla_p__7__7) true)))
                     (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__7)
                                                 (<= tla_p__7__7 N)))
                                       (= (select crit tla_p__7__7) true)
                                       (= (select (lambda ((tla_z__9 Int))
                                    (and (<= 1 tla_z__9) (<= tla_z__9 N))) tla_r__12__8) true))
                                  (= tla_p__7__7 tla_r__12__8))
                             (= (select (tla_fn2_dom_val (select network__map
                                                                 tla_p__7__7))
                                        tla_r__12__8)
                                true)))
                     (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__7)
                                                 (<= tla_p__7__7 N)))
                                       (= (select crit tla_p__7__7) true)
                                       (= (select (lambda ((tla_z__9 Int))
                                    (and (<= 1 tla_z__9) (<= tla_z__9 N))) tla_r__12__8) true))
                                  (= tla_p__7__7 tla_r__12__8))
                             (= (select network__dom tla_p__7__7) true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar10| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar10|)
                                     (and (<= 1 |#tvar10|) (<= |#tvar10| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select (tla_fn3_dom_val (select req__map
                                                               tla_p__7__4))
                                      tla_p__7__4)
                              true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar9| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar9|)
                                     (and (<= 1 |#tvar9|) (<= |#tvar9| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select req__dom tla_p__7__4) true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar8| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar8|)
                                     (and (<= 1 |#tvar8|) (<= |#tvar8| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select (tla_fn3_dom_val (select req__map
                                                               tla_p__7__4))
                                      tla_q__11__6)
                              true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar7| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar7|)
                                     (and (<= 1 |#tvar7|) (<= |#tvar7| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select req__dom tla_p__7__4) true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar6| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar6|)
                                     (and (<= 1 |#tvar6|) (<= |#tvar6| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select (tla_fn3_dom_val (select req__map
                                                               tla_p__7__4))
                                      tla_p__7__4)
                              true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar5| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar5|)
                                     (and (<= 1 |#tvar5|) (<= |#tvar5| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select req__dom tla_p__7__4) true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar4| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar4|)
                                     (and (<= 1 |#tvar4|) (<= |#tvar4| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select (tla_fn3_dom_val (select req__map
                                                               tla_p__7__4))
                                      tla_q__11__6)
                              true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar3| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar3|)
                                     (and (<= 1 |#tvar3|) (<= |#tvar3| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select req__dom tla_p__7__4) true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar2| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar2|)
                                     (and (<= 1 |#tvar2|) (<= |#tvar2| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select (tla_fn3_dom_val (select req__map
                                                               tla_p__7__4))
                                      tla_q__11__6)
                              true)))
                     (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
                       (=> (and (and true
                                     (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N)))
                                (forall ((|#tvar1| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar1|)
                                     (and (<= 1 |#tvar1|) (<= |#tvar1| N))))
                                (and true
                                     (and (<= 1 tla_q__11__6)
                                          (<= tla_q__11__6 N))
                                     (not (= tla_q__11__6 tla_p__7__4))))
                           (= (select req__dom tla_p__7__4) true)))
                     (forall ((tla_p__7__4 Int))
                       (=> (and true (<= 1 tla_p__7__4) (<= tla_p__7__4 N))
                           (= (select ack__dom tla_p__7__4) true)))
                     (forall ((tla_p__7__1 Int))
                       (=> (and (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
                                (= (select (tla_fn3_map_val (select req__map
                                                                    tla_p__7__1))
                                           tla_p__7__1)
                                   0))
                           (= (select clock__dom tla_p__7__1) true)))
                     (forall ((tla_p__7__1 Int))
                       (=> (and (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
                                (= (select (tla_fn3_map_val (select req__map
                                                                    tla_p__7__1))
                                           tla_p__7__1)
                                   0))
                           (= (select req__dom tla_p__7__1) true)))
                     (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__1)
                                                 (<= tla_p__7__1 N)))
                                       (= (select (tla_fn3_map_val (select req__map
                                                                           tla_p__7__1))
                                                  tla_p__7__1)
                                          0)
                                       (= (select (lambda ((tla_z__3 Int))
                                    (and (<= 1 tla_z__3) (<= tla_z__3 N))) tla_r__10__2) true))
                                  (not (= tla_p__7__1 tla_r__10__2)))
                             (= (select clock__dom tla_p__7__1) true)))
                     (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__1)
                                                 (<= tla_p__7__1 N)))
                                       (= (select (tla_fn3_map_val (select req__map
                                                                           tla_p__7__1))
                                                  tla_p__7__1)
                                          0)
                                       (= (select (lambda ((tla_z__3 Int))
                                    (and (<= 1 tla_z__3) (<= tla_z__3 N))) tla_r__10__2) true))
                                  (not (= tla_p__7__1 tla_r__10__2)))
                             (= (select (tla_fn2_dom_val (select network__map
                                                                 tla_p__7__1))
                                        tla_r__10__2)
                                true)))
                     (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__1)
                                                 (<= tla_p__7__1 N)))
                                       (= (select (tla_fn3_map_val (select req__map
                                                                           tla_p__7__1))
                                                  tla_p__7__1)
                                          0)
                                       (= (select (lambda ((tla_z__3 Int))
                                    (and (<= 1 tla_z__3) (<= tla_z__3 N))) tla_r__10__2) true))
                                  (not (= tla_p__7__1 tla_r__10__2)))
                             (= (select network__dom tla_p__7__1) true)))
                     (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__1)
                                                 (<= tla_p__7__1 N)))
                                       (= (select (tla_fn3_map_val (select req__map
                                                                           tla_p__7__1))
                                                  tla_p__7__1)
                                          0)
                                       (= (select (lambda ((tla_z__3 Int))
                                    (and (<= 1 tla_z__3) (<= tla_z__3 N))) tla_r__10__2) true))
                                  (= tla_p__7__1 tla_r__10__2))
                             (= (select (tla_fn2_dom_val (select network__map
                                                                 tla_p__7__1))
                                        tla_r__10__2)
                                true)))
                     (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
                       (=> (and (and (and true
                                            (and (<= 1 tla_p__7__1)
                                                 (<= tla_p__7__1 N)))
                                       (= (select (tla_fn3_map_val (select req__map
                                                                           tla_p__7__1))
                                                  tla_p__7__1)
                                          0)
                                       (= (select (lambda ((tla_z__3 Int))
                                    (and (<= 1 tla_z__3) (<= tla_z__3 N))) tla_r__10__2) true))
                                  (= tla_p__7__1 tla_r__10__2))
                             (= (select network__dom tla_p__7__1) true)))
                     (forall ((tla_p__7__1 Int))
                       (=> (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
                           (= (select (tla_fn3_dom_val (select req__map
                                                               tla_p__7__1))
                                      tla_p__7__1)
                              true)))
                     (forall ((tla_p__7__1 Int))
                       (=> (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
                           (= (select req__dom tla_p__7__1) true)))
                     (Inv N
                          maxClock
                          network__dom
                          network__map
                          req__dom
                          req__map
                          crit
                          ack__dom
                          ack__map
                          clock__dom
                          clock__map)
                     (forall ((tla_p__7__1 Int))
                       (=> (and (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
                                (= (select (tla_fn3_map_val (select req__map
                                                                    tla_p__7__1))
                                           tla_p__7__1)
                                   0))
                           (Inv N
                                maxClock
                                network__dom
                                (ite (select network__dom tla_p__7__1)
                                     (store network__map
                                            tla_p__7__1
                                            (tla_fn2_mk (lambda ((tla_z__3 Int))
                                                          (and (<= 1 tla_z__3)
                                                               (<= tla_z__3 N)))
                                                        (lambda ((tla_r__10__2 Int))
                                                          (ite (select (lambda ((tla_z__3 Int))
                                                                       (and (<= 1
                                                                                tla_z__3)
                                                                            (<= tla_z__3
                                                                                N)))
                                                                         tla_r__10__2)
                                                                 (ite (= tla_p__7__1
                                                                         tla_r__10__2)
                                                                      (select (tla_fn2_map_val (select network__map
                                                                                                       tla_p__7__1))
                                                                              tla_r__10__2)
                                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                       tla_p__7__1))
                                                                                                              tla_r__10__2))
                                                                                     1)
                                                                                  (store (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                           tla_p__7__1))
                                                                                                                  tla_r__10__2))
                                                                                         (+ (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                              tla_p__7__1))
                                                                                                                     tla_r__10__2))
                                                                                            1)
                                                                                         (tla_dt1_mk (select clock__map
                                                                                                             tla_p__7__1)
                                                                                                     0))))
                                                                 (tla_sq1_mk 0
                                                                             ((as const
                                                                                  (Array Int
                                                                                         |tla_dt1|))
                                                                               (tla_dt1_mk 0
                                                                                           0)))))))
                                     network__map)
                                req__dom
                                (ite (select req__dom tla_p__7__1)
                                     (store req__map
                                            tla_p__7__1
                                            (tla_fn3_mk (tla_fn3_dom_val (select req__map
                                                                                 tla_p__7__1))
                                                        (ite (select (tla_fn3_dom_val (select req__map
                                                                                              tla_p__7__1))
                                                                     tla_p__7__1)
                                                             (store (tla_fn3_map_val (select req__map
                                                                                             tla_p__7__1))
                                                                    tla_p__7__1
                                                                    (select clock__map
                                                                            tla_p__7__1))
                                                             (tla_fn3_map_val (select req__map
                                                                                      tla_p__7__1)))))
                                     req__map)
                                crit
                                ack__dom
                                (ite (select ack__dom tla_p__7__1)
                                     (store ack__map
                                            tla_p__7__1
                                            (store ((as const (Array Int Bool))
                                                     false)
                                                   tla_p__7__1
                                                   true))
                                     ack__map)
                                clock__dom
                                clock__map)))
                     (forall ((tla_p__7__4 Int))
                       (=> (and (and true (<= 1 tla_p__7__4) (<= tla_p__7__4 N))
                                (forall ((|#tvar0| Int))
                                  (= (select (select ack__map tla_p__7__4)
                                             |#tvar0|)
                                     (and (<= 1 |#tvar0|) (<= |#tvar0| N))))
                                (forall ((tla_q__11__6 Int))
                                  (=> (and true
                                           (and (<= 1 tla_q__11__6)
                                                (<= tla_q__11__6 N))
                                           (not (= tla_q__11__6 tla_p__7__4)))
                                      (or (= (select (tla_fn3_map_val (select req__map
                                                                              tla_p__7__4))
                                                     tla_q__11__6)
                                             0)
                                          (< (select (tla_fn3_map_val (select req__map
                                                                              tla_p__7__4))
                                                     tla_p__7__4)
                                             (select (tla_fn3_map_val (select req__map
                                                                              tla_p__7__4))
                                                     tla_q__11__6))
                                          (and (= (select (tla_fn3_map_val (select req__map
                                                                                   tla_p__7__4))
                                                          tla_p__7__4)
                                                  (select (tla_fn3_map_val (select req__map
                                                                                   tla_p__7__4))
                                                          tla_q__11__6))
                                               (< tla_p__7__4 tla_q__11__6))))))
                           (Inv N
                                maxClock
                                network__dom
                                network__map
                                req__dom
                                req__map
                                (store crit tla_p__7__4 true)
                                ack__dom
                                ack__map
                                clock__dom
                                clock__map)))
                     (forall ((tla_p__7__7 Int))
                       (=> (and (and true (<= 1 tla_p__7__7) (<= tla_p__7__7 N))
                                (= (select crit tla_p__7__7) true))
                           (Inv N
                                maxClock
                                network__dom
                                (ite (select network__dom tla_p__7__7)
                                     (store network__map
                                            tla_p__7__7
                                            (tla_fn2_mk (lambda ((tla_z__9 Int))
                                                          (and (<= 1 tla_z__9)
                                                               (<= tla_z__9 N)))
                                                        (lambda ((tla_r__12__8 Int))
                                                          (ite (select (lambda ((tla_z__9 Int))
                                                                       (and (<= 1
                                                                                tla_z__9)
                                                                            (<= tla_z__9
                                                                                N)))
                                                                         tla_r__12__8)
                                                                 (ite (= tla_p__7__7
                                                                         tla_r__12__8)
                                                                      (select (tla_fn2_map_val (select network__map
                                                                                                       tla_p__7__7))
                                                                              tla_r__12__8)
                                                                      (tla_sq1_mk (+ (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                       tla_p__7__7))
                                                                                                              tla_r__12__8))
                                                                                     1)
                                                                                  (store (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                           tla_p__7__7))
                                                                                                                  tla_r__12__8))
                                                                                         (+ (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                              tla_p__7__7))
                                                                                                                     tla_r__12__8))
                                                                                            1)
                                                                                         (tla_dt1_mk 0
                                                                                                     1))))
                                                                 (tla_sq1_mk 0
                                                                             ((as const
                                                                                  (Array Int
                                                                                         |tla_dt1|))
                                                                               (tla_dt1_mk 0
                                                                                           0)))))))
                                     network__map)
                                req__dom
                                (ite (select req__dom tla_p__7__7)
                                     (store req__map
                                            tla_p__7__7
                                            (tla_fn3_mk (tla_fn3_dom_val (select req__map
                                                                                 tla_p__7__7))
                                                        (ite (select (tla_fn3_dom_val (select req__map
                                                                                              tla_p__7__7))
                                                                     tla_p__7__7)
                                                             (store (tla_fn3_map_val (select req__map
                                                                                             tla_p__7__7))
                                                                    tla_p__7__7
                                                                    0)
                                                             (tla_fn3_map_val (select req__map
                                                                                      tla_p__7__7)))))
                                     req__map)
                                (store crit tla_p__7__7 false)
                                ack__dom
                                (ite (select ack__dom tla_p__7__7)
                                     (store ack__map
                                            tla_p__7__7
                                            ((as const (Array Int Bool)) false))
                                     ack__map)
                                clock__dom
                                clock__map)))
                     (forall ((tla_p__8__10 Int) (tla_q__9__11 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__10)
                                               (<= tla_p__8__10 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__11)
                                               (<= tla_q__9__11 N))
                                          (not (= tla_q__9__11 tla_p__8__10)))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__11))
                                                     tla_p__8__10)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__11))
                                                                                      tla_p__8__10))
                                                             1))
                                   0))
                           (Inv N
                                maxClock
                                network__dom
                                (ite (select network__dom tla_p__8__10)
                                     (store (ite (select network__dom
                                                         tla_q__9__11)
                                                 (store network__map
                                                        tla_q__9__11
                                                        (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                             tla_q__9__11))
                                                                    (ite (select (tla_fn2_dom_val (select network__map
                                                                                                          tla_q__9__11))
                                                                                 tla_p__8__10)
                                                                         (store (tla_fn2_map_val (select network__map
                                                                                                         tla_q__9__11))
                                                                                tla_p__8__10
                                                                                (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                 tla_q__9__11))
                                                                                                                        tla_p__8__10))
                                                                                               1)
                                                                                            (lambda ((tla_i__12 Int))
                                                                                              (ite (and (<= 1
                                                                                                            tla_i__12)
                                                                                                        (<= tla_i__12
                                                                                                            (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                 tla_q__9__11))
                                                                                                                                        tla_p__8__10))
                                                                                                               1)))
                                                                                                   (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                             tla_q__9__11))
                                                                                                                                    tla_p__8__10))
                                                                                                           (+ tla_i__12
                                                                                                              1))
                                                                                                   (tla_dt1_mk 0
                                                                                                               0)))))
                                                                         (tla_fn2_map_val (select network__map
                                                                                                  tla_q__9__11)))))
                                                 network__map)
                                            tla_p__8__10
                                            (tla_fn2_mk (tla_fn2_dom_val (select (ite (select network__dom
                                                                                              tla_q__9__11)
                                                                                      (store network__map
                                                                                             tla_q__9__11
                                                                                             (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                                                                  tla_q__9__11))
                                                                                                         (ite (select (tla_fn2_dom_val (select network__map
                                                                                                                                               tla_q__9__11))
                                                                                                                      tla_p__8__10)
                                                                                                              (store (tla_fn2_map_val (select network__map
                                                                                                                                              tla_q__9__11))
                                                                                                                     tla_p__8__10
                                                                                                                     (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                      tla_q__9__11))
                                                                                                                                                             tla_p__8__10))
                                                                                                                                    1)
                                                                                                                                 (lambda ((tla_i__13 Int))
                                                                                                                                   (ite (and (<= 1
                                                                                                                                                 tla_i__13)
                                                                                                                                             (<= tla_i__13
                                                                                                                                                 (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                      tla_q__9__11))
                                                                                                                                                                             tla_p__8__10))
                                                                                                                                                    1)))
                                                                                                                                        (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                  tla_q__9__11))
                                                                                                                                                                         tla_p__8__10))
                                                                                                                                                (+ tla_i__13
                                                                                                                                                   1))
                                                                                                                                        (tla_dt1_mk 0
                                                                                                                                                    0)))))
                                                                                                              (tla_fn2_map_val (select network__map
                                                                                                                                       tla_q__9__11)))))
                                                                                      network__map)
                                                                                 tla_p__8__10))
                                                        (ite (select (tla_fn2_dom_val (select (ite (select network__dom
                                                                                                           tla_q__9__11)
                                                                                                   (store network__map
                                                                                                          tla_q__9__11
                                                                                                          (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                                                                               tla_q__9__11))
                                                                                                                      (ite (select (tla_fn2_dom_val (select network__map
                                                                                                                                                            tla_q__9__11))
                                                                                                                                   tla_p__8__10)
                                                                                                                           (store (tla_fn2_map_val (select network__map
                                                                                                                                                           tla_q__9__11))
                                                                                                                                  tla_p__8__10
                                                                                                                                  (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                   tla_q__9__11))
                                                                                                                                                                          tla_p__8__10))
                                                                                                                                                 1)
                                                                                                                                              (lambda ((tla_i__13 Int))
                                                                                                                                                (ite (and (<= 1
                                                                                                                                                              tla_i__13)
                                                                                                                                                          (<= tla_i__13
                                                                                                                                                              (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                                   tla_q__9__11))
                                                                                                                                                                                          tla_p__8__10))
                                                                                                                                                                 1)))
                                                                                                                                                     (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                               tla_q__9__11))
                                                                                                                                                                                      tla_p__8__10))
                                                                                                                                                             (+ tla_i__13
                                                                                                                                                                1))
                                                                                                                                                     (tla_dt1_mk 0
                                                                                                                                                                 0)))))
                                                                                                                           (tla_fn2_map_val (select network__map
                                                                                                                                                    tla_q__9__11)))))
                                                                                                   network__map)
                                                                                              tla_p__8__10))
                                                                     tla_q__9__11)
                                                             (store (tla_fn2_map_val (select (ite (select network__dom
                                                                                                          tla_q__9__11)
                                                                                                  (store network__map
                                                                                                         tla_q__9__11
                                                                                                         (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                                                                              tla_q__9__11))
                                                                                                                     (ite (select (tla_fn2_dom_val (select network__map
                                                                                                                                                           tla_q__9__11))
                                                                                                                                  tla_p__8__10)
                                                                                                                          (store (tla_fn2_map_val (select network__map
                                                                                                                                                          tla_q__9__11))
                                                                                                                                 tla_p__8__10
                                                                                                                                 (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                  tla_q__9__11))
                                                                                                                                                                         tla_p__8__10))
                                                                                                                                                1)
                                                                                                                                             (lambda ((tla_i__13 Int))
                                                                                                                                               (ite (and (<= 1
                                                                                                                                                             tla_i__13)
                                                                                                                                                         (<= tla_i__13
                                                                                                                                                             (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                                  tla_q__9__11))
                                                                                                                                                                                         tla_p__8__10))
                                                                                                                                                                1)))
                                                                                                                                                    (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                              tla_q__9__11))
                                                                                                                                                                                     tla_p__8__10))
                                                                                                                                                            (+ tla_i__13
                                                                                                                                                               1))
                                                                                                                                                    (tla_dt1_mk 0
                                                                                                                                                                0)))))
                                                                                                                          (tla_fn2_map_val (select network__map
                                                                                                                                                   tla_q__9__11)))))
                                                                                                  network__map)
                                                                                             tla_p__8__10))
                                                                    tla_q__9__11
                                                                    (tla_sq1_mk (+ (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                     tla_p__8__10))
                                                                                                            tla_q__9__11))
                                                                                   1)
                                                                                (store (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                         tla_p__8__10))
                                                                                                                tla_q__9__11))
                                                                                       (+ (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                            tla_p__8__10))
                                                                                                                   tla_q__9__11))
                                                                                          1)
                                                                                       (tla_dt1_mk 0
                                                                                                   2))))
                                                             (tla_fn2_map_val (select (ite (select network__dom
                                                                                                   tla_q__9__11)
                                                                                           (store network__map
                                                                                                  tla_q__9__11
                                                                                                  (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                                                                       tla_q__9__11))
                                                                                                              (ite (select (tla_fn2_dom_val (select network__map
                                                                                                                                                    tla_q__9__11))
                                                                                                                           tla_p__8__10)
                                                                                                                   (store (tla_fn2_map_val (select network__map
                                                                                                                                                   tla_q__9__11))
                                                                                                                          tla_p__8__10
                                                                                                                          (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                           tla_q__9__11))
                                                                                                                                                                  tla_p__8__10))
                                                                                                                                         1)
                                                                                                                                      (lambda ((tla_i__13 Int))
                                                                                                                                        (ite (and (<= 1
                                                                                                                                                      tla_i__13)
                                                                                                                                                  (<= tla_i__13
                                                                                                                                                      (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                           tla_q__9__11))
                                                                                                                                                                                  tla_p__8__10))
                                                                                                                                                         1)))
                                                                                                                                             (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                                                                       tla_q__9__11))
                                                                                                                                                                              tla_p__8__10))
                                                                                                                                                     (+ tla_i__13
                                                                                                                                                        1))
                                                                                                                                             (tla_dt1_mk 0
                                                                                                                                                         0)))))
                                                                                                                   (tla_fn2_map_val (select network__map
                                                                                                                                            tla_q__9__11)))))
                                                                                           network__map)
                                                                                      tla_p__8__10)))))
                                     (ite (select network__dom tla_q__9__11)
                                          (store network__map
                                                 tla_q__9__11
                                                 (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                      tla_q__9__11))
                                                             (ite (select (tla_fn2_dom_val (select network__map
                                                                                                   tla_q__9__11))
                                                                          tla_p__8__10)
                                                                  (store (tla_fn2_map_val (select network__map
                                                                                                  tla_q__9__11))
                                                                         tla_p__8__10
                                                                         (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                          tla_q__9__11))
                                                                                                                 tla_p__8__10))
                                                                                        1)
                                                                                     (lambda ((tla_i__12 Int))
                                                                                       (ite (and (<= 1
                                                                                                     tla_i__12)
                                                                                                 (<= tla_i__12
                                                                                                     (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                          tla_q__9__11))
                                                                                                                                 tla_p__8__10))
                                                                                                        1)))
                                                                                            (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                      tla_q__9__11))
                                                                                                                             tla_p__8__10))
                                                                                                    (+ tla_i__12
                                                                                                       1))
                                                                                            (tla_dt1_mk 0
                                                                                                        0)))))
                                                                  (tla_fn2_map_val (select network__map
                                                                                           tla_q__9__11)))))
                                          network__map))
                                req__dom
                                (ite (select req__dom tla_p__8__10)
                                     (store req__map
                                            tla_p__8__10
                                            (tla_fn3_mk (tla_fn3_dom_val (select req__map
                                                                                 tla_p__8__10))
                                                        (ite (select (tla_fn3_dom_val (select req__map
                                                                                              tla_p__8__10))
                                                                     tla_q__9__11)
                                                             (store (tla_fn3_map_val (select req__map
                                                                                             tla_p__8__10))
                                                                    tla_q__9__11
                                                                    (tla_dt1_clock_val
                                                                      (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                tla_q__9__11))
                                                                                                       tla_p__8__10))
                                                                              1)))
                                                             (tla_fn3_map_val (select req__map
                                                                                      tla_p__8__10)))))
                                     req__map)
                                crit
                                ack__dom
                                ack__map
                                clock__dom
                                (ite (select clock__dom tla_p__8__10)
                                     (store clock__map
                                            tla_p__8__10
                                            (ite (> (tla_dt1_clock_val
                                                      (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                tla_q__9__11))
                                                                                       tla_p__8__10))
                                                              1))
                                                    (select clock__map
                                                            tla_p__8__10))
                                                 (+ (tla_dt1_clock_val
                                                      (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                tla_q__9__11))
                                                                                       tla_p__8__10))
                                                              1))
                                                    1)
                                                 (+ (select clock__map
                                                            tla_p__8__10)
                                                    1)))
                                     clock__map))))
                     (forall ((tla_p__8__14 Int) (tla_q__9__15 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__14)
                                               (<= tla_p__8__14 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__15)
                                               (<= tla_q__9__15 N))
                                          (not (= tla_q__9__15 tla_p__8__14)))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__15))
                                                     tla_p__8__14)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__15))
                                                                                      tla_p__8__14))
                                                             1))
                                   2))
                           (Inv N
                                maxClock
                                network__dom
                                (ite (select network__dom tla_q__9__15)
                                     (store network__map
                                            tla_q__9__15
                                            (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                 tla_q__9__15))
                                                        (ite (select (tla_fn2_dom_val (select network__map
                                                                                              tla_q__9__15))
                                                                     tla_p__8__14)
                                                             (store (tla_fn2_map_val (select network__map
                                                                                             tla_q__9__15))
                                                                    tla_p__8__14
                                                                    (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                     tla_q__9__15))
                                                                                                            tla_p__8__14))
                                                                                   1)
                                                                                (lambda ((tla_i__16 Int))
                                                                                  (ite (and (<= 1
                                                                                                tla_i__16)
                                                                                            (<= tla_i__16
                                                                                                (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                     tla_q__9__15))
                                                                                                                            tla_p__8__14))
                                                                                                   1)))
                                                                                       (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                 tla_q__9__15))
                                                                                                                        tla_p__8__14))
                                                                                               (+ tla_i__16
                                                                                                  1))
                                                                                       (tla_dt1_mk 0
                                                                                                   0)))))
                                                             (tla_fn2_map_val (select network__map
                                                                                      tla_q__9__15)))))
                                     network__map)
                                req__dom
                                req__map
                                crit
                                ack__dom
                                (ite (select ack__dom tla_p__8__14)
                                     (store ack__map
                                            tla_p__8__14
                                            (store (select ack__map
                                                           tla_p__8__14)
                                                   tla_q__9__15
                                                   true))
                                     ack__map)
                                clock__dom
                                clock__map)))
                     (forall ((tla_p__8__17 Int) (tla_q__9__18 Int))
                       (=> (and (and (and true
                                          (and (<= 1 tla_p__8__17)
                                               (<= tla_p__8__17 N)))
                                     (and true
                                          (and (<= 1 tla_q__9__18)
                                               (<= tla_q__9__18 N))
                                          (not (= tla_q__9__18 tla_p__8__17)))
                                     (not (= (select (tla_fn2_map_val (select network__map
                                                                              tla_q__9__18))
                                                     tla_p__8__17)
                                             (tla_sq1_mk 0
                                                         ((as const
                                                              (Array Int
                                                                     |tla_dt1|))
                                                           (tla_dt1_mk 0 0))))))
                                (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                               tla_q__9__18))
                                                                                      tla_p__8__17))
                                                             1))
                                   1))
                           (Inv N
                                maxClock
                                network__dom
                                (ite (select network__dom tla_q__9__18)
                                     (store network__map
                                            tla_q__9__18
                                            (tla_fn2_mk (tla_fn2_dom_val (select network__map
                                                                                 tla_q__9__18))
                                                        (ite (select (tla_fn2_dom_val (select network__map
                                                                                              tla_q__9__18))
                                                                     tla_p__8__17)
                                                             (store (tla_fn2_map_val (select network__map
                                                                                             tla_q__9__18))
                                                                    tla_p__8__17
                                                                    (tla_sq1_mk (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                     tla_q__9__18))
                                                                                                            tla_p__8__17))
                                                                                   1)
                                                                                (lambda ((tla_i__19 Int))
                                                                                  (ite (and (<= 1
                                                                                                tla_i__19)
                                                                                            (<= tla_i__19
                                                                                                (- (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                     tla_q__9__18))
                                                                                                                            tla_p__8__17))
                                                                                                   1)))
                                                                                       (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                                                                                 tla_q__9__18))
                                                                                                                        tla_p__8__17))
                                                                                               (+ tla_i__19
                                                                                                  1))
                                                                                       (tla_dt1_mk 0
                                                                                                   0)))))
                                                             (tla_fn2_map_val (select network__map
                                                                                      tla_q__9__18)))))
                                     network__map)
                                req__dom
                                (ite (select req__dom tla_p__8__17)
                                     (store req__map
                                            tla_p__8__17
                                            (tla_fn3_mk (tla_fn3_dom_val (select req__map
                                                                                 tla_p__8__17))
                                                        (ite (select (tla_fn3_dom_val (select req__map
                                                                                              tla_p__8__17))
                                                                     tla_q__9__18)
                                                             (store (tla_fn3_map_val (select req__map
                                                                                             tla_p__8__17))
                                                                    tla_q__9__18
                                                                    0)
                                                             (tla_fn3_map_val (select req__map
                                                                                      tla_p__8__17)))))
                                     req__map)
                                crit
                                ack__dom
                                ack__map
                                clock__dom
                                clock__map)))))))))
(set-info :candidates (Inv ((N Int) (maxClock Int) (network__dom (Array Int Bool)) (network__map (Array Int |tla_fn2|)) (req__dom (Array Int Bool)) (req__map (Array Int |tla_fn3|)) (crit (Array Int Bool)) (ack__dom (Array Int Bool)) (ack__map (Array Int (Array Int Bool))) (clock__dom (Array Int Bool)) (clock__map (Array Int Int))) ((forall ((tla_p__32 Int))
  (=> (and true (= (select crit tla_p__32) true))
      (forall ((tla_q__33 Int))
        (=> (and true (= (select crit tla_q__33) true)) (= tla_p__32 tla_q__33))))) (forall ((tla_p__34 Int))
  (=> (and true (<= 1 tla_p__34) (<= tla_p__34 N))
      (forall ((tla_q__35 Int))
        (=> (and true (<= 1 tla_q__35) (<= tla_q__35 N))
            (<= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                                  tla_p__34))
                                         tla_q__35))
                3))))) (forall ((tla_q__35 Int) (tla_p__34 Int))
  (=> (and true
           (<= 1 tla_p__34)
           (<= tla_p__34 N)
           true
           (<= 1 tla_q__35)
           (<= tla_q__35 N))
      (= (select (tla_fn2_dom_val (select network__map tla_p__34)) tla_q__35)
         true))) (forall ((tla_q__35 Int) (tla_p__34 Int))
  (=> (and true
           (<= 1 tla_p__34)
           (<= tla_p__34 N)
           true
           (<= 1 tla_q__35)
           (<= tla_q__35 N))
      (= (select network__dom tla_p__34) true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__18))
                                                                 tla_p__8__17))
                                        1))
              1))
      (= (select req__dom tla_p__8__17) true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__18))
                                                                 tla_p__8__17))
                                        1))
              1))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__18))
                                   tla_p__8__17))
          1))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__18))
                                                                 tla_p__8__17))
                                        1))
              1))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__18))
                 tla_p__8__17)
         true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__18))
                                                                 tla_p__8__17))
                                        1))
              1))
      (= (select network__dom tla_q__9__18) true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__18))
                                   tla_p__8__17))
          1))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__18))
                 tla_p__8__17)
         true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__18))
                           tla_p__8__17)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (= (select network__dom tla_q__9__18) true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17)))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__18))
                 tla_p__8__17)
         true))) (forall ((tla_q__9__18 Int) (tla_p__8__17 Int))
  (=> (and true
           (<= 1 tla_p__8__17)
           (<= tla_p__8__17 N)
           true
           (<= 1 tla_q__9__18)
           (<= tla_q__9__18 N)
           (not (= tla_q__9__18 tla_p__8__17)))
      (= (select network__dom tla_q__9__18) true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__15))
                                                                 tla_p__8__14))
                                        1))
              2))
      (= (select ack__dom tla_p__8__14) true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__15))
                                                                 tla_p__8__14))
                                        1))
              2))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__15))
                                   tla_p__8__14))
          1))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__15))
                                                                 tla_p__8__14))
                                        1))
              2))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__15))
                 tla_p__8__14)
         true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__15))
                                                                 tla_p__8__14))
                                        1))
              2))
      (= (select network__dom tla_q__9__15) true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__15))
                                   tla_p__8__14))
          1))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__15))
                 tla_p__8__14)
         true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__15))
                           tla_p__8__14)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (= (select network__dom tla_q__9__15) true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14)))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__15))
                 tla_p__8__14)
         true))) (forall ((tla_q__9__15 Int) (tla_p__8__14 Int))
  (=> (and true
           (<= 1 tla_p__8__14)
           (<= tla_p__8__14 N)
           true
           (<= 1 tla_q__9__15)
           (<= tla_q__9__15 N)
           (not (= tla_q__9__15 tla_p__8__14)))
      (= (select network__dom tla_q__9__15) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0)
           (not (> (tla_dt1_clock_val
                     (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                               tla_q__9__11))
                                                      tla_p__8__10))
                             1))
                   (select clock__map tla_p__8__10))))
      (= (select clock__dom tla_p__8__10) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0)
           (> (tla_dt1_clock_val
                (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                          tla_q__9__11))
                                                 tla_p__8__10))
                        1))
              (select clock__map tla_p__8__10)))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10))
          1))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0)
           (> (tla_dt1_clock_val
                (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                          tla_q__9__11))
                                                 tla_p__8__10))
                        1))
              (select clock__map tla_p__8__10)))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__11))
                 tla_p__8__10)
         true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0)
           (> (tla_dt1_clock_val
                (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                          tla_q__9__11))
                                                 tla_p__8__10))
                        1))
              (select clock__map tla_p__8__10)))
      (= (select network__dom tla_q__9__11) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10))
          1))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__11))
                 tla_p__8__10)
         true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (= (select network__dom tla_q__9__11) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (= (select clock__dom tla_p__8__10) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (= (select req__dom tla_p__8__10) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (= (select (tla_fn2_dom_val (select network__map tla_p__8__10))
                 tla_q__9__11)
         true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0)))))
           (= (tla_dt1_type_val (select (tla_sq1_map_val (select (tla_fn2_map_val (select network__map
                                                                                          tla_q__9__11))
                                                                 tla_p__8__10))
                                        1))
              0))
      (= (select network__dom tla_p__8__10) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (>= (tla_sq1_len_val (select (tla_fn2_map_val (select network__map
                                                            tla_q__9__11))
                                   tla_p__8__10))
          1))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__11))
                 tla_p__8__10)
         true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10))
           (not (= (select (tla_fn2_map_val (select network__map tla_q__9__11))
                           tla_p__8__10)
                   (tla_sq1_mk 0
                               ((as const
                                    (Array Int
                                           |tla_dt1|))
                                 (tla_dt1_mk 0 0))))))
      (= (select network__dom tla_q__9__11) true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10)))
      (= (select (tla_fn2_dom_val (select network__map tla_q__9__11))
                 tla_p__8__10)
         true))) (forall ((tla_q__9__11 Int) (tla_p__8__10 Int))
  (=> (and true
           (<= 1 tla_p__8__10)
           (<= tla_p__8__10 N)
           true
           (<= 1 tla_q__9__11)
           (<= tla_q__9__11 N)
           (not (= tla_q__9__11 tla_p__8__10)))
      (= (select network__dom tla_q__9__11) true))) (forall ((tla_p__7__7 Int))
  (=> (and true
           (<= 1 tla_p__7__7)
           (<= tla_p__7__7 N)
           (= (select crit tla_p__7__7) true))
      (= (select req__dom tla_p__7__7) true))) (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
  (=> (and true
           (and (<= 1 tla_p__7__7) (<= tla_p__7__7 N))
           (= (select crit tla_p__7__7) true)
           (= (select (lambda ((tla_z__9 Int))
                        (and (<= 1 tla_z__9) (<= tla_z__9 N)))
                      tla_r__12__8)
              true)
           (not (= tla_p__7__7 tla_r__12__8)))
      (= (select (tla_fn2_dom_val (select network__map tla_p__7__7))
                 tla_r__12__8)
         true))) (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
  (=> (and true
           (and (<= 1 tla_p__7__7) (<= tla_p__7__7 N))
           (= (select crit tla_p__7__7) true)
           (= (select (lambda ((tla_z__9 Int))
                        (and (<= 1 tla_z__9) (<= tla_z__9 N)))
                      tla_r__12__8)
              true)
           (not (= tla_p__7__7 tla_r__12__8)))
      (= (select network__dom tla_p__7__7) true))) (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
  (=> (and true
           (and (<= 1 tla_p__7__7) (<= tla_p__7__7 N))
           (= (select crit tla_p__7__7) true)
           (= (select (lambda ((tla_z__9 Int))
                        (and (<= 1 tla_z__9) (<= tla_z__9 N)))
                      tla_r__12__8)
              true)
           (= tla_p__7__7 tla_r__12__8))
      (= (select (tla_fn2_dom_val (select network__map tla_p__7__7))
                 tla_r__12__8)
         true))) (forall ((tla_r__12__8 Int) (tla_p__7__7 Int))
  (=> (and true
           (and (<= 1 tla_p__7__7) (<= tla_p__7__7 N))
           (= (select crit tla_p__7__7) true)
           (= (select (lambda ((tla_z__9 Int))
                        (and (<= 1 tla_z__9) (<= tla_z__9 N)))
                      tla_r__12__8)
              true)
           (= tla_p__7__7 tla_r__12__8))
      (= (select network__dom tla_p__7__7) true))) (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
  (=> (and true
           (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N))
           (forall ((|#tvar11| Int))
             (= (select (select ack__map tla_p__7__4) |#tvar11|)
                (and (<= 1 |#tvar11|) (<= |#tvar11| N))))
           true
           (<= 1 tla_q__11__6)
           (<= tla_q__11__6 N)
           (not (= tla_q__11__6 tla_p__7__4)))
      (= (select (tla_fn3_dom_val (select req__map tla_p__7__4)) tla_p__7__4)
         true))) (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
  (=> (and true
           (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N))
           (forall ((|#tvar12| Int))
             (= (select (select ack__map tla_p__7__4) |#tvar12|)
                (and (<= 1 |#tvar12|) (<= |#tvar12| N))))
           true
           (<= 1 tla_q__11__6)
           (<= tla_q__11__6 N)
           (not (= tla_q__11__6 tla_p__7__4)))
      (= (select req__dom tla_p__7__4) true))) (forall ((tla_q__11__6 Int) (tla_p__7__4 Int))
  (=> (and true
           (and (<= 1 tla_p__7__4) (<= tla_p__7__4 N))
           (forall ((|#tvar13| Int))
             (= (select (select ack__map tla_p__7__4) |#tvar13|)
                (and (<= 1 |#tvar13|) (<= |#tvar13| N))))
           true
           (<= 1 tla_q__11__6)
           (<= tla_q__11__6 N)
           (not (= tla_q__11__6 tla_p__7__4)))
      (= (select (tla_fn3_dom_val (select req__map tla_p__7__4)) tla_q__11__6)
         true))) (forall ((tla_p__7__4 Int))
  (=> (and true (<= 1 tla_p__7__4) (<= tla_p__7__4 N))
      (= (select ack__dom tla_p__7__4) true))) (forall ((tla_p__7__1 Int))
  (=> (and true
           (<= 1 tla_p__7__1)
           (<= tla_p__7__1 N)
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0))
      (= (select clock__dom tla_p__7__1) true))) (forall ((tla_p__7__1 Int))
  (=> (and true
           (<= 1 tla_p__7__1)
           (<= tla_p__7__1 N)
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0))
      (= (select req__dom tla_p__7__1) true))) (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
  (=> (and true
           (and (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0)
           (= (select (lambda ((tla_z__3 Int))
                        (and (<= 1 tla_z__3) (<= tla_z__3 N)))
                      tla_r__10__2)
              true)
           (not (= tla_p__7__1 tla_r__10__2)))
      (= (select clock__dom tla_p__7__1) true))) (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
  (=> (and true
           (and (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0)
           (= (select (lambda ((tla_z__3 Int))
                        (and (<= 1 tla_z__3) (<= tla_z__3 N)))
                      tla_r__10__2)
              true)
           (not (= tla_p__7__1 tla_r__10__2)))
      (= (select (tla_fn2_dom_val (select network__map tla_p__7__1))
                 tla_r__10__2)
         true))) (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
  (=> (and true
           (and (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0)
           (= (select (lambda ((tla_z__3 Int))
                        (and (<= 1 tla_z__3) (<= tla_z__3 N)))
                      tla_r__10__2)
              true)
           (not (= tla_p__7__1 tla_r__10__2)))
      (= (select network__dom tla_p__7__1) true))) (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
  (=> (and true
           (and (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0)
           (= (select (lambda ((tla_z__3 Int))
                        (and (<= 1 tla_z__3) (<= tla_z__3 N)))
                      tla_r__10__2)
              true)
           (= tla_p__7__1 tla_r__10__2))
      (= (select (tla_fn2_dom_val (select network__map tla_p__7__1))
                 tla_r__10__2)
         true))) (forall ((tla_r__10__2 Int) (tla_p__7__1 Int))
  (=> (and true
           (and (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
           (= (select (tla_fn3_map_val (select req__map tla_p__7__1))
                      tla_p__7__1)
              0)
           (= (select (lambda ((tla_z__3 Int))
                        (and (<= 1 tla_z__3) (<= tla_z__3 N)))
                      tla_r__10__2)
              true)
           (= tla_p__7__1 tla_r__10__2))
      (= (select network__dom tla_p__7__1) true))) (forall ((tla_p__7__1 Int))
  (=> (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
      (= (select (tla_fn3_dom_val (select req__map tla_p__7__1)) tla_p__7__1)
         true))) (forall ((tla_p__7__1 Int))
  (=> (and true (<= 1 tla_p__7__1) (<= tla_p__7__1 N))
      (= (select req__dom tla_p__7__1) true))))))
(check-sat)
