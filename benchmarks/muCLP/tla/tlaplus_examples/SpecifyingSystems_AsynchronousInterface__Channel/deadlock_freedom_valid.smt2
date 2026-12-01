; The problem "deadlock freedom" of the TLA+ specification benchmarks/TLA/tlaplus-examples/SpecifyingSystems_AsynchronousInterface__Channel/Channel.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_dt1| 0)) (((tla_dt1_mk (tla_dt1_ack_val Int) (tla_dt1_rdy_val Int) (tla_dt1_val_val Int)))))
(declare-fun Inv
             ((Array Int Bool) |tla_dt1|)
             Bool)
(declare-fun nu () Bool)
(assert (forall ((Data (Array Int Bool)))
  (forall ((tla_chan__next__2 |tla_dt1|))
    (=> (and true
             (= (select Data (tla_dt1_val_val tla_chan__next__2)) true)
             (or (= (tla_dt1_rdy_val tla_chan__next__2) 0)
                 (= (tla_dt1_rdy_val tla_chan__next__2) 1))
             (or (= (tla_dt1_ack_val tla_chan__next__2) 0)
                 (= (tla_dt1_ack_val tla_chan__next__2) 1))
             (= (tla_dt1_ack_val tla_chan__next__2)
                (tla_dt1_rdy_val tla_chan__next__2)))
        (Inv Data tla_chan__next__2)))))
(assert (and nu
     (forall ((Data (Array Int Bool))
              (chan |tla_dt1|))
       (= (Inv Data chan)
          (and (or (exists ((tla_d__1__1 Int))
                     (and true
                          (= (select Data tla_d__1__1) true)
                          (= (tla_dt1_rdy_val chan) (tla_dt1_ack_val chan))))
                   (not (= (tla_dt1_rdy_val chan) (tla_dt1_ack_val chan))))
               (Inv Data chan)
               (forall ((tla_d__1__1 Int))
                 (=> (and true
                          (= (select Data tla_d__1__1) true)
                          (= (tla_dt1_rdy_val chan) (tla_dt1_ack_val chan)))
                     (Inv Data
                          (tla_dt1_mk (tla_dt1_ack_val (tla_dt1_mk (tla_dt1_ack_val chan)
                                                                   (tla_dt1_rdy_val chan)
                                                                   tla_d__1__1))
                                      (- 1 (tla_dt1_rdy_val chan))
                                      (tla_dt1_val_val (tla_dt1_mk (tla_dt1_ack_val chan)
                                                                   (tla_dt1_rdy_val chan)
                                                                   tla_d__1__1))))))
               (=> (not (= (tla_dt1_rdy_val chan) (tla_dt1_ack_val chan)))
                   (Inv Data
                        (tla_dt1_mk (- 1 (tla_dt1_ack_val chan))
                                    (tla_dt1_rdy_val chan)
                                    (tla_dt1_val_val chan)))))))))
(set-info :candidates (Inv ((Data (Array Int Bool)) (chan |tla_dt1|)) ((= (select Data (tla_dt1_val_val chan)) true) (or (= (tla_dt1_rdy_val chan) 0) (= (tla_dt1_rdy_val chan) 1)) (or (= (tla_dt1_ack_val chan) 0) (= (tla_dt1_ack_val chan) 1)) (or (exists ((tla_d__1__1 Int))
      (and true
           (= (select Data tla_d__1__1) true)
           (= (tla_dt1_rdy_val chan) (tla_dt1_ack_val chan))))
    (not (= (tla_dt1_rdy_val chan) (tla_dt1_ack_val chan)))))))
(check-sat)
