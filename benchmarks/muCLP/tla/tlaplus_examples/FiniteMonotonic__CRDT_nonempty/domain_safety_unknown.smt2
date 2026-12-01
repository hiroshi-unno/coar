; The problem "domain safety" of the TLA+ specification benchmarks/TLA/tlaplus-examples/FiniteMonotonic__CRDT/CRDT_nonempty.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_fn1| 0)) (((tla_fn1_mk (tla_fn1_dom_val (Array Int Bool)) (tla_fn1_map_val (Array Int Int))))))
(declare-fun Inv
             ((Array Int Bool)
              (Array Int Bool)
              (Array Int |tla_fn1|))
             Bool)
(declare-fun nu () Bool)
(assert (forall ((Node (Array Int Bool)))
  (=> (not (= Node ((as const (Array Int Bool)) false)))
      (=> true
          (Inv Node
               Node
               (lambda ((tla_n__1__5 Int))
                 (ite (select Node tla_n__1__5)
                      (tla_fn1_mk Node
                                  (lambda ((tla_o__2__6 Int))
                                    (ite (select Node tla_o__2__6) 0 0)))
                      (tla_fn1_mk ((as const (Array Int Bool)) false)
                                  ((as const (Array Int Int)) 0)))))))))
(assert (and nu
     (forall ((Node (Array Int Bool))
              (counter__dom (Array Int Bool))
              (counter__map (Array Int
                                   |tla_fn1|)))
       (= (Inv Node counter__dom counter__map)
            (=> (not (= Node ((as const (Array Int Bool)) false)))
                (and (forall ((tla_o__9__14 Int)
                              (tla_n__8__13 Int)
                              (tla_n__4__2 Int)
                              (tla_o__5__3 Int))
                       (=> (and true
                                (= (select Node tla_n__4__2) true)
                                true
                                (= (select Node tla_o__5__3) true)
                                true
                                (= (select Node tla_n__8__13) true)
                                true
                                (= (select Node tla_o__9__14) true))
                           (= (select (tla_fn1_dom_val (select (ite (select counter__dom
                                                                            tla_o__5__3)
                                                                    (store counter__map
                                                                           tla_o__5__3
                                                                           (tla_fn1_mk Node
                                                                                       (lambda ((tla_nodeView__7__4 Int))
                                                                                         (ite (select Node
                                                                                                      tla_nodeView__7__4)
                                                                                              (ite (> (select (tla_fn1_map_val (select counter__map
                                                                                                                                       tla_n__4__2))
                                                                                                              tla_nodeView__7__4)
                                                                                                      (select (tla_fn1_map_val (select counter__map
                                                                                                                                       tla_o__5__3))
                                                                                                              tla_nodeView__7__4))
                                                                                                   (select (tla_fn1_map_val (select counter__map
                                                                                                                                    tla_n__4__2))
                                                                                                           tla_nodeView__7__4)
                                                                                                   (select (tla_fn1_map_val (select counter__map
                                                                                                                                    tla_o__5__3))
                                                                                                           tla_nodeView__7__4))
                                                                                              0))))
                                                                    counter__map)
                                                               tla_n__8__13))
                                      tla_o__9__14)
                              true)))
                     (forall ((tla_o__9__14 Int)
                           (tla_n__8__13 Int)
                           (tla_n__4__2 Int)
                           (tla_o__5__3 Int))
                    (=> (and true
                             (= (select Node tla_n__4__2) true)
                             true
                             (= (select Node tla_o__5__3) true)
                             true
                             (= (select Node tla_n__8__13) true)
                             true
                             (= (select Node tla_o__9__14) true))
                        (= (select counter__dom tla_n__8__13) true)))
                     (forall ((tla_o__9__14 Int)
                              (tla_n__8__13 Int)
                              (tla_n__4__2 Int)
                              (tla_o__5__3 Int))
                       (=> (and true
                                (= (select Node tla_n__4__2) true)
                                true
                                (= (select Node tla_o__5__3) true)
                                true
                                (= (select Node tla_n__8__13) true)
                                true
                                (= (select Node tla_o__9__14) true))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_n__8__13))
                                      tla_o__9__14)
                              true)))
                     (forall ((tla_o__9__14 Int)
                           (tla_n__8__13 Int)
                           (tla_n__4__2 Int)
                           (tla_o__5__3 Int))
                    (=> (and true
                             (= (select Node tla_n__4__2) true)
                             true
                             (= (select Node tla_o__5__3) true)
                             true
                             (= (select Node tla_n__8__13) true)
                             true
                             (= (select Node tla_o__9__14) true))
                        (= (select counter__dom tla_n__8__13) true)))
                     (forall ((tla_o__9__12 Int)
                              (tla_n__8__11 Int)
                              (tla_n__3__1 Int))
                       (=> (and (and true
                                     (= (select Node tla_n__3__1) true)
                                     true
                                     (= (select Node tla_n__8__11) true))
                                true
                                (= (select Node tla_o__9__12) true))
                           (= (select (tla_fn1_dom_val (select (ite (select counter__dom
                                                                            tla_n__3__1)
                                                                    (store counter__map
                                                                           tla_n__3__1
                                                                           (tla_fn1_mk (tla_fn1_dom_val (select counter__map
                                                                                                                tla_n__3__1))
                                                                                       (ite (select (tla_fn1_dom_val (select counter__map
                                                                                                                             tla_n__3__1))
                                                                                                    tla_n__3__1)
                                                                                            (store (tla_fn1_map_val (select counter__map
                                                                                                                            tla_n__3__1))
                                                                                                   tla_n__3__1
                                                                                                   (+ (select (tla_fn1_map_val (select counter__map
                                                                                                                                       tla_n__3__1))
                                                                                                              tla_n__3__1)
                                                                                                      1))
                                                                                            (tla_fn1_map_val (select counter__map
                                                                                                                     tla_n__3__1)))))
                                                                    counter__map)
                                                               tla_n__8__11))
                                      tla_o__9__12)
                              true)))
                     (forall ((tla_o__9__12 Int)
                           (tla_n__8__11 Int)
                           (tla_n__3__1 Int))
                    (=> (and (and true
                                  (= (select Node tla_n__3__1) true)
                                  true
                                  (= (select Node tla_n__8__11) true))
                             true
                             (= (select Node tla_o__9__12) true))
                        (= (select counter__dom tla_n__8__11) true)))
                     (forall ((tla_o__9__12 Int)
                              (tla_n__8__11 Int)
                              (tla_n__3__1 Int))
                       (=> (and (and true
                                     (= (select Node tla_n__3__1) true)
                                     true
                                     (= (select Node tla_n__8__11) true))
                                true
                                (= (select Node tla_o__9__12) true))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_n__8__11))
                                      tla_o__9__12)
                              true)))
                     (forall ((tla_o__9__12 Int)
                           (tla_n__8__11 Int)
                           (tla_n__3__1 Int))
                    (=> (and (and true
                                  (= (select Node tla_n__3__1) true)
                                  true
                                  (= (select Node tla_n__8__11) true))
                             true
                             (= (select Node tla_o__9__12) true))
                        (= (select counter__dom tla_n__8__11) true)))
                     (forall ((tla_o__10 Int) (tla_n__9 Int))
                       (=> (and (and true (= (select Node tla_n__9) true))
                                (and true (= (select Node tla_o__10) true)))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_n__9))
                                      tla_n__9)
                              true)))
                     (forall ((tla_o__10 Int) (tla_n__9 Int))
                       (=> (and (and true (= (select Node tla_n__9) true))
                                (and true (= (select Node tla_o__10) true)))
                           (= (select counter__dom tla_n__9) true)))
                     (forall ((tla_o__10 Int) (tla_n__9 Int))
                       (=> (and (and true (= (select Node tla_n__9) true))
                                (and true (= (select Node tla_o__10) true)))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_o__10))
                                      tla_n__9)
                              true)))
                     (forall ((tla_o__10 Int) (tla_n__9 Int))
                       (=> (and (and true (= (select Node tla_n__9) true))
                                (and true (= (select Node tla_o__10) true)))
                           (= (select counter__dom tla_o__10) true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and (and true
                                          (= (select Node tla_n__4__2) true)
                                          true
                                          (= (select Node tla_o__5__3) true))
                                     (= (select Node tla_nodeView__7__4) true))
                                (not (> (select (tla_fn1_map_val (select counter__map
                                                                         tla_n__4__2))
                                                tla_nodeView__7__4)
                                        (select (tla_fn1_map_val (select counter__map
                                                                         tla_o__5__3))
                                                tla_nodeView__7__4))))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_o__5__3))
                                      tla_nodeView__7__4)
                              true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and (and true
                                          (= (select Node tla_n__4__2) true)
                                          true
                                          (= (select Node tla_o__5__3) true))
                                     (= (select Node tla_nodeView__7__4) true))
                                (not (> (select (tla_fn1_map_val (select counter__map
                                                                         tla_n__4__2))
                                                tla_nodeView__7__4)
                                        (select (tla_fn1_map_val (select counter__map
                                                                         tla_o__5__3))
                                                tla_nodeView__7__4))))
                           (= (select counter__dom tla_o__5__3) true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and (and true
                                          (= (select Node tla_n__4__2) true)
                                          true
                                          (= (select Node tla_o__5__3) true))
                                     (= (select Node tla_nodeView__7__4) true))
                                (> (select (tla_fn1_map_val (select counter__map
                                                                    tla_n__4__2))
                                           tla_nodeView__7__4)
                                   (select (tla_fn1_map_val (select counter__map
                                                                    tla_o__5__3))
                                           tla_nodeView__7__4)))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_n__4__2))
                                      tla_nodeView__7__4)
                              true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and (and true
                                          (= (select Node tla_n__4__2) true)
                                          true
                                          (= (select Node tla_o__5__3) true))
                                     (= (select Node tla_nodeView__7__4) true))
                                (> (select (tla_fn1_map_val (select counter__map
                                                                    tla_n__4__2))
                                           tla_nodeView__7__4)
                                   (select (tla_fn1_map_val (select counter__map
                                                                    tla_o__5__3))
                                           tla_nodeView__7__4)))
                           (= (select counter__dom tla_n__4__2) true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and true
                                     (= (select Node tla_n__4__2) true)
                                     true
                                     (= (select Node tla_o__5__3) true))
                                (= (select Node tla_nodeView__7__4) true))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_n__4__2))
                                      tla_nodeView__7__4)
                              true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and true
                                     (= (select Node tla_n__4__2) true)
                                     true
                                     (= (select Node tla_o__5__3) true))
                                (= (select Node tla_nodeView__7__4) true))
                           (= (select counter__dom tla_n__4__2) true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and true
                                     (= (select Node tla_n__4__2) true)
                                     true
                                     (= (select Node tla_o__5__3) true))
                                (= (select Node tla_nodeView__7__4) true))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_o__5__3))
                                      tla_nodeView__7__4)
                              true)))
                     (forall ((tla_nodeView__7__4 Int)
                              (tla_o__5__3 Int)
                              (tla_n__4__2 Int))
                       (=> (and (and true
                                     (= (select Node tla_n__4__2) true)
                                     true
                                     (= (select Node tla_o__5__3) true))
                                (= (select Node tla_nodeView__7__4) true))
                           (= (select counter__dom tla_o__5__3) true)))
                     (forall ((tla_n__3__1 Int))
                       (=> (and true (= (select Node tla_n__3__1) true))
                           (= (select (tla_fn1_dom_val (select counter__map
                                                               tla_n__3__1))
                                      tla_n__3__1)
                              true)))
                     (forall ((tla_n__3__1 Int))
                    (=> (and true (= (select Node tla_n__3__1) true))
                        (= (select counter__dom tla_n__3__1) true)))
                     (forall ((tla_n__3__1 Int))
                    (=> (and true (= (select Node tla_n__3__1) true))
                        (= (select counter__dom tla_n__3__1) true)))
                     (Inv Node counter__dom counter__map)
                     (forall ((tla_n__3__1 Int))
                       (=> (and true (= (select Node tla_n__3__1) true))
                           (Inv Node
                                counter__dom
                                (ite (select counter__dom tla_n__3__1)
                                     (store counter__map
                                            tla_n__3__1
                                            (tla_fn1_mk (tla_fn1_dom_val (select counter__map
                                                                                 tla_n__3__1))
                                                        (ite (select (tla_fn1_dom_val (select counter__map
                                                                                              tla_n__3__1))
                                                                     tla_n__3__1)
                                                             (store (tla_fn1_map_val (select counter__map
                                                                                             tla_n__3__1))
                                                                    tla_n__3__1
                                                                    (+ (select (tla_fn1_map_val (select counter__map
                                                                                                        tla_n__3__1))
                                                                               tla_n__3__1)
                                                                       1))
                                                             (tla_fn1_map_val (select counter__map
                                                                                      tla_n__3__1)))))
                                     counter__map))))
                     (forall ((tla_n__4__2 Int) (tla_o__5__3 Int))
                       (=> (and (and true (= (select Node tla_n__4__2) true))
                                (and true (= (select Node tla_o__5__3) true)))
                           (Inv Node
                                counter__dom
                                (ite (select counter__dom tla_o__5__3)
                                     (store counter__map
                                            tla_o__5__3
                                            (tla_fn1_mk Node
                                                        (lambda ((tla_nodeView__7__4 Int))
                                                          (ite (select Node
                                                                       tla_nodeView__7__4)
                                                               (ite (> (select (tla_fn1_map_val (select counter__map
                                                                                                        tla_n__4__2))
                                                                               tla_nodeView__7__4)
                                                                       (select (tla_fn1_map_val (select counter__map
                                                                                                        tla_o__5__3))
                                                                               tla_nodeView__7__4))
                                                                    (select (tla_fn1_map_val (select counter__map
                                                                                                     tla_n__4__2))
                                                                            tla_nodeView__7__4)
                                                                    (select (tla_fn1_map_val (select counter__map
                                                                                                     tla_o__5__3))
                                                                            tla_nodeView__7__4))
                                                               0))))
                                     counter__map))))))))))
(set-info :candidates (Inv ((Node (Array Int Bool)) (counter__dom (Array Int Bool)) (counter__map (Array Int |tla_fn1|))) ((forall ((tla_z__7 Int))
  (=> true
      (and (=> (= (select counter__dom tla_z__7) true)
               (= (select Node tla_z__7) true))
           (=> (= (select Node tla_z__7) true)
               (= (select counter__dom tla_z__7) true))))) (forall ((tla_z__7 Int))
  (=> (and true (= (select Node tla_z__7) true))
      (and (forall ((tla_z__8 Int))
             (=> true
                 (and (=> (= (select (tla_fn1_dom_val (select counter__map
                                                              tla_z__7))
                                     tla_z__8)
                             true)
                          (= (select Node tla_z__8) true))
                      (=> (= (select Node tla_z__8) true)
                          (= (select (tla_fn1_dom_val (select counter__map
                                                              tla_z__7))
                                     tla_z__8)
                             true)))))
           (forall ((tla_z__8 Int))
             (=> (and true (= (select Node tla_z__8) true))
                 (>= (select (tla_fn1_map_val (select counter__map tla_z__7))
                             tla_z__8)
                     0)))
           (forall ((tla_z__8 Int))
             (=> (not (= (select (tla_fn1_dom_val (select counter__map tla_z__7))
                                 tla_z__8)
                         true))
                 (= (select (tla_fn1_map_val (select counter__map tla_z__7))
                            tla_z__8)
                    0)))))) (forall ((tla_z__7 Int))
  (=> (not (= (select counter__dom tla_z__7) true))
      (= (select counter__map tla_z__7)
         (tla_fn1_mk ((as const (Array Int Bool)) false)
                     ((as const (Array Int Int)) 0))))) (forall ((tla_n__9 Int))
  (=> (and true (= (select Node tla_n__9) true))
      (forall ((tla_o__10 Int))
        (=> (and true (= (select Node tla_o__10) true))
            (>= (select (tla_fn1_map_val (select counter__map tla_n__9))
                        tla_n__9)
                (select (tla_fn1_map_val (select counter__map tla_o__10))
                        tla_n__9)))))) (forall ((tla_o__9__14 Int)
         (tla_n__8__13 Int)
         (tla_n__4__2 Int)
         (tla_o__5__3 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           true
           (= (select Node tla_n__8__13) true)
           true
           (= (select Node tla_o__9__14) true))
      (= (select (tla_fn1_dom_val (select (ite (select counter__dom tla_o__5__3)
                                               (store counter__map
                                                      tla_o__5__3
                                                      (tla_fn1_mk Node
                                                                  (lambda ((tla_nodeView__7__4 Int))
                                                                    (ite (select Node
                                                                                 tla_nodeView__7__4)
                                                                         (ite (> (select (tla_fn1_map_val (select counter__map
                                                                                                                  tla_n__4__2))
                                                                                         tla_nodeView__7__4)
                                                                                 (select (tla_fn1_map_val (select counter__map
                                                                                                                  tla_o__5__3))
                                                                                         tla_nodeView__7__4))
                                                                              (select (tla_fn1_map_val (select counter__map
                                                                                                               tla_n__4__2))
                                                                                      tla_nodeView__7__4)
                                                                              (select (tla_fn1_map_val (select counter__map
                                                                                                               tla_o__5__3))
                                                                                      tla_nodeView__7__4))
                                                                         0))))
                                               counter__map)
                                          tla_n__8__13))
                 tla_o__9__14)
         true))) (forall ((tla_o__9__14 Int)
         (tla_n__8__13 Int)
         (tla_n__4__2 Int)
         (tla_o__5__3 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           true
           (= (select Node tla_n__8__13) true)
           true
           (= (select Node tla_o__9__14) true))
      (= (select counter__dom tla_n__8__13) true))) (forall ((tla_o__9__14 Int)
         (tla_n__8__13 Int)
         (tla_n__4__2 Int)
         (tla_o__5__3 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           true
           (= (select Node tla_n__8__13) true)
           true
           (= (select Node tla_o__9__14) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_n__8__13))
                 tla_o__9__14)
         true))) (forall ((tla_o__9__12 Int) (tla_n__8__11 Int) (tla_n__3__1 Int))
  (=> (and true
           (= (select Node tla_n__3__1) true)
           true
           (= (select Node tla_n__8__11) true)
           true
           (= (select Node tla_o__9__12) true))
      (= (select (tla_fn1_dom_val (select (ite (select counter__dom tla_n__3__1)
                                               (store counter__map
                                                      tla_n__3__1
                                                      (tla_fn1_mk (tla_fn1_dom_val (select counter__map
                                                                                           tla_n__3__1))
                                                                  (ite (select (tla_fn1_dom_val (select counter__map
                                                                                                        tla_n__3__1))
                                                                               tla_n__3__1)
                                                                       (store (tla_fn1_map_val (select counter__map
                                                                                                       tla_n__3__1))
                                                                              tla_n__3__1
                                                                              (+ (select (tla_fn1_map_val (select counter__map
                                                                                                                  tla_n__3__1))
                                                                                         tla_n__3__1)
                                                                                 1))
                                                                       (tla_fn1_map_val (select counter__map
                                                                                                tla_n__3__1)))))
                                               counter__map)
                                          tla_n__8__11))
                 tla_o__9__12)
         true))) (forall ((tla_o__9__12 Int) (tla_n__8__11 Int) (tla_n__3__1 Int))
  (=> (and true
           (= (select Node tla_n__3__1) true)
           true
           (= (select Node tla_n__8__11) true)
           true
           (= (select Node tla_o__9__12) true))
      (= (select counter__dom tla_n__8__11) true))) (forall ((tla_o__9__12 Int) (tla_n__8__11 Int) (tla_n__3__1 Int))
  (=> (and true
           (= (select Node tla_n__3__1) true)
           true
           (= (select Node tla_n__8__11) true)
           true
           (= (select Node tla_o__9__12) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_n__8__11))
                 tla_o__9__12)
         true))) (forall ((tla_o__10 Int) (tla_n__9 Int))
  (=> (and true
           (= (select Node tla_n__9) true)
           true
           (= (select Node tla_o__10) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_n__9)) tla_n__9)
         true))) (forall ((tla_o__10 Int) (tla_n__9 Int))
  (=> (and true
           (= (select Node tla_n__9) true)
           true
           (= (select Node tla_o__10) true))
      (= (select counter__dom tla_n__9) true))) (forall ((tla_o__10 Int) (tla_n__9 Int))
  (=> (and true
           (= (select Node tla_n__9) true)
           true
           (= (select Node tla_o__10) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_o__10)) tla_n__9)
         true))) (forall ((tla_o__10 Int) (tla_n__9 Int))
  (=> (and true
           (= (select Node tla_n__9) true)
           true
           (= (select Node tla_o__10) true))
      (= (select counter__dom tla_o__10) true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true)
           (not (> (select (tla_fn1_map_val (select counter__map tla_n__4__2))
                           tla_nodeView__7__4)
                   (select (tla_fn1_map_val (select counter__map tla_o__5__3))
                           tla_nodeView__7__4))))
      (= (select (tla_fn1_dom_val (select counter__map tla_o__5__3))
                 tla_nodeView__7__4)
         true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true)
           (not (> (select (tla_fn1_map_val (select counter__map tla_n__4__2))
                           tla_nodeView__7__4)
                   (select (tla_fn1_map_val (select counter__map tla_o__5__3))
                           tla_nodeView__7__4))))
      (= (select counter__dom tla_o__5__3) true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true)
           (> (select (tla_fn1_map_val (select counter__map tla_n__4__2))
                      tla_nodeView__7__4)
              (select (tla_fn1_map_val (select counter__map tla_o__5__3))
                      tla_nodeView__7__4)))
      (= (select (tla_fn1_dom_val (select counter__map tla_n__4__2))
                 tla_nodeView__7__4)
         true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true)
           (> (select (tla_fn1_map_val (select counter__map tla_n__4__2))
                      tla_nodeView__7__4)
              (select (tla_fn1_map_val (select counter__map tla_o__5__3))
                      tla_nodeView__7__4)))
      (= (select counter__dom tla_n__4__2) true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_n__4__2))
                 tla_nodeView__7__4)
         true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true))
      (= (select counter__dom tla_n__4__2) true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_o__5__3))
                 tla_nodeView__7__4)
         true))) (forall ((tla_nodeView__7__4 Int) (tla_o__5__3 Int) (tla_n__4__2 Int))
  (=> (and true
           (= (select Node tla_n__4__2) true)
           true
           (= (select Node tla_o__5__3) true)
           (= (select Node tla_nodeView__7__4) true))
      (= (select counter__dom tla_o__5__3) true))) (forall ((tla_n__3__1 Int))
  (=> (and true (= (select Node tla_n__3__1) true))
      (= (select (tla_fn1_dom_val (select counter__map tla_n__3__1))
                 tla_n__3__1)
         true))) (forall ((tla_n__3__1 Int))
  (=> (and true (= (select Node tla_n__3__1) true))
      (= (select counter__dom tla_n__3__1) true))))))
(check-sat)
