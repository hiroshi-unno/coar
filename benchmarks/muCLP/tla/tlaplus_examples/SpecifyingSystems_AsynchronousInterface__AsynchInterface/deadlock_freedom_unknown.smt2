; The problem "deadlock freedom" of the TLA+ specification benchmarks/TLA/tlaplus-examples/SpecifyingSystems_AsynchronousInterface__AsynchInterface/AsynchInterface.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-fun Inv ((Array Int Bool) Int Int Int) Bool)
(declare-fun nu () Bool)
(assert (forall ((Data (Array Int Bool)))
  (forall ((tla_rdy__next__2 Int) (tla_val_next__3 Int))
    (=> (and true
             (or (= tla_rdy__next__2 0) (= tla_rdy__next__2 1))
             true
             (= (select Data tla_val_next__3) true))
        (Inv Data tla_val_next__3 tla_rdy__next__2 tla_rdy__next__2)))))
(assert (and nu
     (forall ((Data (Array Int Bool)) (val Int) (rdy Int) (ack Int))
       (= (Inv Data val rdy ack)
          (and (or (exists ((tla_val_next__1 Int))
                     (and (= rdy ack)
                          true
                          (= (select Data tla_val_next__1) true)))
                   (not (= rdy ack)))
               (Inv Data val rdy ack)
               (forall ((tla_val_next__1 Int))
                 (=> (and (= rdy ack)
                          true
                          (= (select Data tla_val_next__1) true))
                     (Inv Data tla_val_next__1 (- 1 rdy) ack)))
               (=> (not (= rdy ack)) (Inv Data val rdy (- 1 ack))))))))
(set-info :candidates (Inv ((Data (Array Int Bool)) (val Int) (rdy Int) (ack Int)) ((= (select Data val) true) (or (= rdy 0) (= rdy 1)) (or (= ack 0) (= ack 1)) (or (exists ((tla_val_next__1 Int))
      (and (= rdy ack) true (= (select Data tla_val_next__1) true)))
    (not (= rdy ack))))))
(check-sat)
