; The problem "deadlock freedom" of the TLA+ specification benchmarks/TLA/tlaplus-examples/SpecifyingSystems_FIFO__InnerFIFO/InnerFIFO.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_dt1| 0)) (((tla_dt1_mk (tla_dt1_ack_val Int) (tla_dt1_rdy_val Int) (tla_dt1_val_val Int)))))
(declare-datatypes ((|tla_sq1| 0)) (((tla_sq1_mk (tla_sq1_len_val Int) (tla_sq1_map_val (Array Int Int))))))
(declare-fun Inv
             ((Array Int Bool)
              |tla_dt1|
              |tla_sq1|
              |tla_dt1|)
             Bool)
(declare-fun nu () Bool)
(assert (forall ((Message (Array Int Bool)))
  (forall ((tla_out__next__3 |tla_dt1|)
           (tla_in__next__4 |tla_dt1|))
    (=> (and true
             (= (select Message (tla_dt1_val_val tla_out__next__3)) true)
             (or (= (tla_dt1_rdy_val tla_out__next__3) 0)
                 (= (tla_dt1_rdy_val tla_out__next__3) 1))
             (or (= (tla_dt1_ack_val tla_out__next__3) 0)
                 (= (tla_dt1_ack_val tla_out__next__3) 1))
             true
             (= (select Message (tla_dt1_val_val tla_in__next__4)) true)
             (or (= (tla_dt1_rdy_val tla_in__next__4) 0)
                 (= (tla_dt1_rdy_val tla_in__next__4) 1))
             (or (= (tla_dt1_ack_val tla_in__next__4) 0)
                 (= (tla_dt1_ack_val tla_in__next__4) 1))
             (= (tla_dt1_ack_val tla_in__next__4)
                (tla_dt1_rdy_val tla_in__next__4))
             (= (tla_dt1_ack_val tla_out__next__3)
                (tla_dt1_rdy_val tla_out__next__3)))
        (Inv Message
             tla_out__next__3
             (tla_sq1_mk 0 ((as const (Array Int Int)) 0))
             tla_in__next__4)))))
(assert (and nu
     (forall ((Message (Array Int Bool))
              (out |tla_dt1|)
              (q |tla_sq1|)
              (in |tla_dt1|))
       (= (Inv Message out q in)
          (and (or (exists ((tla_msg__1__1 Int))
                     (and true
                          (= (select Message tla_msg__1__1) true)
                          (= (tla_dt1_rdy_val in) (tla_dt1_ack_val in))))
                   (not (= (tla_dt1_rdy_val in) (tla_dt1_ack_val in)))
                   (and (not (= q (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
                        (= (tla_dt1_rdy_val out) (tla_dt1_ack_val out)))
                   (not (= (tla_dt1_rdy_val out) (tla_dt1_ack_val out))))
               (Inv Message out q in)
               (forall ((tla_msg__1__1 Int))
                 (=> (and true
                          (= (select Message tla_msg__1__1) true)
                          (= (tla_dt1_rdy_val in) (tla_dt1_ack_val in)))
                     (Inv Message
                          out
                          q
                          (tla_dt1_mk (tla_dt1_ack_val (tla_dt1_mk (tla_dt1_ack_val in)
                                                                   (tla_dt1_rdy_val in)
                                                                   tla_msg__1__1))
                                      (- 1 (tla_dt1_rdy_val in))
                                      (tla_dt1_val_val (tla_dt1_mk (tla_dt1_ack_val in)
                                                                   (tla_dt1_rdy_val in)
                                                                   tla_msg__1__1))))))
               (=> (not (= (tla_dt1_rdy_val in) (tla_dt1_ack_val in)))
                   (Inv Message
                        out
                        (tla_sq1_mk (+ (tla_sq1_len_val q) 1)
                                    (store (tla_sq1_map_val q)
                                           (+ (tla_sq1_len_val q) 1)
                                           (tla_dt1_val_val in)))
                        (tla_dt1_mk (- 1 (tla_dt1_ack_val in))
                                    (tla_dt1_rdy_val in)
                                    (tla_dt1_val_val in))))
               (=> (and (not (= q (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
                        (= (tla_dt1_rdy_val out) (tla_dt1_ack_val out)))
                   (Inv Message
                        (tla_dt1_mk (tla_dt1_ack_val (tla_dt1_mk (tla_dt1_ack_val out)
                                                                 (tla_dt1_rdy_val out)
                                                                 (select (tla_sq1_map_val q)
                                                                         1)))
                                    (- 1 (tla_dt1_rdy_val out))
                                    (tla_dt1_val_val (tla_dt1_mk (tla_dt1_ack_val out)
                                                                 (tla_dt1_rdy_val out)
                                                                 (select (tla_sq1_map_val q)
                                                                         1))))
                        (tla_sq1_mk (- (tla_sq1_len_val q) 1)
                                    (lambda ((tla_i__2 Int))
                                      (ite (and (<= 1 tla_i__2)
                                                (<= tla_i__2
                                                    (- (tla_sq1_len_val q) 1)))
                                           (select (tla_sq1_map_val q)
                                                   (+ tla_i__2 1))
                                           0)))
                        in))
               (=> (not (= (tla_dt1_rdy_val out) (tla_dt1_ack_val out)))
                   (Inv Message
                        (tla_dt1_mk (- 1 (tla_dt1_ack_val out))
                                    (tla_dt1_rdy_val out)
                                    (tla_dt1_val_val out))
                        q
                        in)))))))
(set-info :candidates (Inv ((Message (Array Int Bool)) (out |tla_dt1|) (q |tla_sq1|) (in |tla_dt1|)) ((= (select Message (tla_dt1_val_val in)) true) (or (= (tla_dt1_rdy_val in) 0) (= (tla_dt1_rdy_val in) 1)) (or (= (tla_dt1_ack_val in) 0) (= (tla_dt1_ack_val in) 1)) (= (select Message (tla_dt1_val_val out)) true) (or (= (tla_dt1_rdy_val out) 0) (= (tla_dt1_rdy_val out) 1)) (or (= (tla_dt1_ack_val out) 0) (= (tla_dt1_ack_val out) 1)) (forall ((tla_i__5 Int))
  (=> (and (<= 1 tla_i__5) (<= tla_i__5 (tla_sq1_len_val q)))
      (= (select Message (select (tla_sq1_map_val q) tla_i__5)) true))) (or (exists ((tla_msg__1__1 Int))
      (and true
           (= (select Message tla_msg__1__1) true)
           (= (tla_dt1_rdy_val in) (tla_dt1_ack_val in))))
    (not (= (tla_dt1_rdy_val in) (tla_dt1_ack_val in)))
    (and (not (= q (tla_sq1_mk 0 ((as const (Array Int Int)) 0))))
         (= (tla_dt1_rdy_val out) (tla_dt1_ack_val out)))
    (not (= (tla_dt1_rdy_val out) (tla_dt1_ack_val out)))))))
(check-sat)
