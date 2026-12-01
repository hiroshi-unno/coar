; The problem "deadlock freedom" of the TLA+ specification benchmarks/TLA/tlaplus-examples/spanning__spanning/spanning.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_dt1| 0)) (((tla_dt1_mk (tla_dt1_1_val Int) (tla_dt1_2_val Int)))))
(declare-fun Inv
             ((Array Int Bool)
              Int
              (Array |tla_dt1| Bool)
              Int
              (Array Int Bool)
              (Array Int Int)
              (Array Int Bool)
              (Array Int Bool)
              (Array |tla_dt1| Bool))
             Bool)
(declare-fun nu () Bool)
(assert (forall ((Proc (Array Int Bool))
         (root Int)
         (nbrs (Array |tla_dt1| Bool))
         (NoPrnt Int))
  (=> (and (not (= (select Proc NoPrnt) true))
           (forall ((tla_z__23 |tla_dt1|))
             (=> (and true (= (select nbrs tla_z__23) true))
                 (and (= (select Proc (tla_dt1_1_val tla_z__23)) true)
                      (= (select Proc (tla_dt1_2_val tla_z__23)) true)))))
      (=> true
          (Inv Proc
               root
               nbrs
               NoPrnt
               Proc
               (lambda ((tla_i__1__10 Int))
                 (ite (select Proc tla_i__1__10) NoPrnt 0))
               Proc
               (lambda ((tla_i__2__11 Int))
                 (ite (select Proc tla_i__2__11) false false))
               ((as const
                    (Array |tla_dt1| Bool))
                 false))))))
(assert (and nu
     (forall ((Proc (Array Int Bool))
              (root Int)
              (nbrs (Array |tla_dt1| Bool))
              (NoPrnt Int)
              (prnt__dom (Array Int Bool))
              (prnt__map (Array Int Int))
              (rpt__dom (Array Int Bool))
              (rpt__map (Array Int Bool))
              (msg (Array |tla_dt1| Bool)))
       (= (Inv Proc root nbrs NoPrnt prnt__dom prnt__map rpt__dom rpt__map msg)
          (=> (and (not (= (select Proc NoPrnt) true))
                   (forall ((tla_z__23 |tla_dt1|))
                     (=> (and true (= (select nbrs tla_z__23) true))
                         (and (= (select Proc (tla_dt1_1_val tla_z__23)) true)
                              (= (select Proc (tla_dt1_2_val tla_z__23)) true)))))
              (and (or (exists ((tla_i__3__1 Int) (tla_j__4__2 Int))
                         (and (and true
                                   (= (select Proc tla_i__3__1) true)
                                   true
                                   (= (select Proc tla_j__4__2) true))
                              (and (not (= tla_i__3__1 root))
                                   (= (select prnt__map tla_i__3__1) NoPrnt)
                                   (= (select msg
                                              (tla_dt1_mk tla_j__4__2
                                                          tla_i__3__1))
                                      true))))
                       (exists ((tla_i__3__3 Int)
                                (tla_j__4__4 Int)
                                (tla_k__5__5 Int))
                         (and true
                              (= (select Proc tla_i__3__3) true)
                              true
                              (= (select Proc tla_j__4__4) true)
                              true
                              (= (select Proc tla_k__5__5) true)
                              (not (and (not (= tla_i__3__3 root))
                                        (= (select prnt__map tla_i__3__3)
                                           NoPrnt)
                                        (= (select msg
                                                   (tla_dt1_mk tla_j__4__4
                                                               tla_i__3__3))
                                           true)))
                              (= (select nbrs
                                         (tla_dt1_mk tla_i__3__3 tla_k__5__5))
                                 true)
                              (or (= tla_i__3__3 root)
                                  (not (= (select prnt__map tla_i__3__3) NoPrnt)))
                              (not (= (select msg
                                              (tla_dt1_mk tla_i__3__3
                                                          tla_k__5__5))
                                      true))))
                       (exists ((tla_i__3__6 Int) (tla_j__4__7 Int))
                         (and (and (and true
                                        (= (select Proc tla_i__3__6) true)
                                        true
                                        (= (select Proc tla_j__4__7) true))
                                   (not (and (not (= tla_i__3__6 root))
                                             (= (select prnt__map tla_i__3__6)
                                                NoPrnt)
                                             (= (select msg
                                                        (tla_dt1_mk tla_j__4__7
                                                                    tla_i__3__6))
                                                true))))
                              (not (= (select prnt__map tla_i__3__6) NoPrnt))
                              (not (= (select rpt__map tla_i__3__6) true))))
                       (exists ((tla_i__3__8 Int) (tla_j__4__9 Int))
                         (and (and true
                                   (= (select Proc tla_i__3__8) true)
                                   true
                                   (= (select Proc tla_j__4__9) true))
                              (not (and (not (= tla_i__3__8 root))
                                        (= (select prnt__map tla_i__3__8)
                                           NoPrnt)
                                        (= (select msg
                                                   (tla_dt1_mk tla_j__4__9
                                                               tla_i__3__8))
                                           true))))))
                   (Inv Proc
                        root
                        nbrs
                        NoPrnt
                        prnt__dom
                        prnt__map
                        rpt__dom
                        rpt__map
                        msg)
                   (forall ((tla_i__3__1 Int) (tla_j__4__2 Int))
                     (=> (and (and true
                                   (= (select Proc tla_i__3__1) true)
                                   true
                                   (= (select Proc tla_j__4__2) true))
                              (and (not (= tla_i__3__1 root))
                                   (= (select prnt__map tla_i__3__1) NoPrnt)
                                   (= (select msg
                                              (tla_dt1_mk tla_j__4__2
                                                          tla_i__3__1))
                                      true)))
                         (Inv Proc
                              root
                              nbrs
                              NoPrnt
                              prnt__dom
                              (ite (select prnt__dom tla_i__3__1)
                                   (store prnt__map tla_i__3__1 tla_j__4__2)
                                   prnt__map)
                              rpt__dom
                              rpt__map
                              msg)))
                   (forall ((tla_i__3__3 Int)
                            (tla_j__4__4 Int)
                            (tla_k__5__5 Int))
                     (=> (and true
                              (= (select Proc tla_i__3__3) true)
                              true
                              (= (select Proc tla_j__4__4) true)
                              true
                              (= (select Proc tla_k__5__5) true)
                              (not (and (not (= tla_i__3__3 root))
                                        (= (select prnt__map tla_i__3__3)
                                           NoPrnt)
                                        (= (select msg
                                                   (tla_dt1_mk tla_j__4__4
                                                               tla_i__3__3))
                                           true)))
                              (= (select nbrs
                                         (tla_dt1_mk tla_i__3__3 tla_k__5__5))
                                 true)
                              (or (= tla_i__3__3 root)
                                  (not (= (select prnt__map tla_i__3__3) NoPrnt)))
                              (not (= (select msg
                                              (tla_dt1_mk tla_i__3__3
                                                          tla_k__5__5))
                                      true)))
                         (Inv Proc
                              root
                              nbrs
                              NoPrnt
                              prnt__dom
                              prnt__map
                              rpt__dom
                              rpt__map
                              (store msg
                                     (tla_dt1_mk tla_i__3__3 tla_k__5__5)
                                     true))))
                   (forall ((tla_i__3__6 Int) (tla_j__4__7 Int))
                     (=> (and (and (and true
                                        (= (select Proc tla_i__3__6) true)
                                        true
                                        (= (select Proc tla_j__4__7) true))
                                   (not (and (not (= tla_i__3__6 root))
                                             (= (select prnt__map tla_i__3__6)
                                                NoPrnt)
                                             (= (select msg
                                                        (tla_dt1_mk tla_j__4__7
                                                                    tla_i__3__6))
                                                true))))
                              (not (= (select prnt__map tla_i__3__6) NoPrnt))
                              (not (= (select rpt__map tla_i__3__6) true)))
                         (Inv Proc
                              root
                              nbrs
                              NoPrnt
                              prnt__dom
                              prnt__map
                              rpt__dom
                              (ite (select rpt__dom tla_i__3__6)
                                   (store rpt__map tla_i__3__6 true)
                                   rpt__map)
                              msg)))
                   (forall ((tla_i__3__8 Int) (tla_j__4__9 Int))
                     (=> (and (and true
                                   (= (select Proc tla_i__3__8) true)
                                   true
                                   (= (select Proc tla_j__4__9) true))
                              (not (and (not (= tla_i__3__8 root))
                                        (= (select prnt__map tla_i__3__8)
                                           NoPrnt)
                                        (= (select msg
                                                   (tla_dt1_mk tla_j__4__9
                                                               tla_i__3__8))
                                           true))))
                         (Inv Proc
                              root
                              nbrs
                              NoPrnt
                              prnt__dom
                              prnt__map
                              rpt__dom
                              rpt__map
                              msg)))))))))
(set-info :candidates (Inv ((Proc (Array Int Bool)) (root Int) (nbrs (Array |tla_dt1| Bool)) (NoPrnt Int) (prnt__dom (Array Int Bool)) (prnt__map (Array Int Int)) (rpt__dom (Array Int Bool)) (rpt__map (Array Int Bool)) (msg (Array |tla_dt1| Bool))) ((forall ((tla_i__12 Int))
  (=> (and true (= (select Proc tla_i__12) true))
      (=> (and (not (= tla_i__12 root)) (= (select prnt__map tla_i__12) NoPrnt))
          (forall ((tla_j__13 Int))
            (=> (and true (= (select Proc tla_j__13) true))
                (not (= (select msg (tla_dt1_mk tla_i__12 tla_j__13)) true))))))) (or (exists ((tla_i__3__1 Int) (tla_j__4__2 Int))
      (and (and (and true (= (select Proc tla_i__3__1) true))
                (and true (= (select Proc tla_j__4__2) true)))
           (and (not (= tla_i__3__1 root))
                (= (select prnt__map tla_i__3__1) NoPrnt)
                (= (select msg (tla_dt1_mk tla_j__4__2 tla_i__3__1)) true))))
    (exists ((tla_i__3__3 Int) (tla_j__4__4 Int) (tla_k__5__5 Int))
      (and true
           (= (select Proc tla_i__3__3) true)
           (and true (= (select Proc tla_j__4__4) true))
           (and true (= (select Proc tla_k__5__5) true))
           (not (and (not (= tla_i__3__3 root))
                     (= (select prnt__map tla_i__3__3) NoPrnt)
                     (= (select msg (tla_dt1_mk tla_j__4__4 tla_i__3__3)) true)))
           (= (select nbrs (tla_dt1_mk tla_i__3__3 tla_k__5__5)) true)
           (or (= tla_i__3__3 root)
               (not (= (select prnt__map tla_i__3__3) NoPrnt)))
           (not (= (select msg (tla_dt1_mk tla_i__3__3 tla_k__5__5)) true))))
    (exists ((tla_i__3__6 Int) (tla_j__4__7 Int))
      (and (and (and (and true (= (select Proc tla_i__3__6) true))
                     (and true (= (select Proc tla_j__4__7) true)))
                (not (and (not (= tla_i__3__6 root))
                          (= (select prnt__map tla_i__3__6) NoPrnt)
                          (= (select msg (tla_dt1_mk tla_j__4__7 tla_i__3__6))
                             true))))
           (not (= (select prnt__map tla_i__3__6) NoPrnt))
           (not (= (select rpt__map tla_i__3__6) true))))
    (exists ((tla_i__3__8 Int) (tla_j__4__9 Int))
      (and (and (and true (= (select Proc tla_i__3__8) true))
                (and true (= (select Proc tla_j__4__9) true)))
           (not (and (not (= tla_i__3__8 root))
                     (= (select prnt__map tla_i__3__8) NoPrnt)
                     (= (select msg (tla_dt1_mk tla_j__4__9 tla_i__3__8)) true)))))))))
(check-sat)
