; The problem "Inv" of the TLA+ specification benchmarks/TLA/tlaplus-examples/TeachingConcurrency__SimpleRegular/SimpleRegular.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-fun Inv
             (Int
              (Array Int Bool)
              (Array Int (Array Int Bool))
              (Array Int Bool)
              (Array Int Int)
              (Array Int Bool)
              (Array Int Int))
             Bool)
(declare-fun nu () Bool)
(assert (forall ((N Int))
  (=> (and (>= N 0) (> N 0))
      (=> true
          (Inv N
               (lambda ((tla_z__7 Int))
                 (and (<= 0 tla_z__7) (<= tla_z__7 (- N 1))))
               (lambda ((tla_i__1__6 Int))
                 (ite (select (lambda ((tla_z__7 Int))
                                (and (<= 0 tla_z__7) (<= tla_z__7 (- N 1))))
                              tla_i__1__6)
                      (store ((as const (Array Int Bool)) false) 0 true)
                      ((as const (Array Int Bool)) false)))
               (lambda ((tla_z__9 Int))
                 (and (<= 0 tla_z__9) (<= tla_z__9 (- N 1))))
               (lambda ((tla_i__2__8 Int))
                 (ite (select (lambda ((tla_z__9 Int))
                                (and (<= 0 tla_z__9) (<= tla_z__9 (- N 1))))
                              tla_i__2__8)
                      0
                      0))
               (lambda ((tla_z__11 Int))
                 (and (<= 0 tla_z__11) (<= tla_z__11 (- N 1))))
               (lambda ((tla_self__3__10 Int))
                 (ite (select (lambda ((tla_z__11 Int))
                                (and (<= 0 tla_z__11) (<= tla_z__11 (- N 1))))
                              tla_self__3__10)
                      0
                      0)))))))
(assert (and nu
     (forall ((N Int)
              (x__dom (Array Int Bool))
              (x__map (Array Int (Array Int Bool)))
              (y__dom (Array Int Bool))
              (y__map (Array Int Int))
              (pc__dom (Array Int Bool))
              (pc__map (Array Int Int)))
       (= (Inv N x__dom x__map y__dom y__map pc__dom pc__map)
          (=> (and (>= N 0) (> N 0))
              (and (forall ((tla_z__18 Int))
                     (=> true
                         (and (=> (= (select x__dom tla_z__18) true)
                                  (and (<= 0 tla_z__18) (<= tla_z__18 (- N 1))))
                              (=> (and (<= 0 tla_z__18) (<= tla_z__18 (- N 1)))
                                  (= (select x__dom tla_z__18) true)))))
                   (forall ((tla_z__18 Int))
                     (=> (and true
                              (and (<= 0 tla_z__18) (<= tla_z__18 (- N 1))))
                         (and (forall ((tla_z__19 Int))
                                (=> (and true
                                         (= (select (select x__map tla_z__18)
                                                    tla_z__19)
                                            true))
                                    (or (= tla_z__19 0) (= tla_z__19 1))))
                              (not (= (select x__map tla_z__18)
                                      ((as const (Array Int Bool)) false))))))
                   (forall ((tla_z__18 Int))
                     (=> (not (= (select x__dom tla_z__18) true))
                         (= (select x__map tla_z__18)
                            ((as const (Array Int Bool)) false))))
                   (forall ((tla_z__20 Int))
                     (=> true
                         (and (=> (= (select y__dom tla_z__20) true)
                                  (and (<= 0 tla_z__20) (<= tla_z__20 (- N 1))))
                              (=> (and (<= 0 tla_z__20) (<= tla_z__20 (- N 1)))
                                  (= (select y__dom tla_z__20) true)))))
                   (forall ((tla_z__20 Int))
                     (=> (and true
                              (and (<= 0 tla_z__20) (<= tla_z__20 (- N 1))))
                         (or (= (select y__map tla_z__20) 0)
                             (= (select y__map tla_z__20) 1))))
                   (forall ((tla_z__20 Int))
                     (=> (not (= (select y__dom tla_z__20) true))
                         (= (select y__map tla_z__20) 0)))
                   (forall ((tla_z__21 Int))
                     (=> true
                         (and (=> (= (select pc__dom tla_z__21) true)
                                  (and (<= 0 tla_z__21) (<= tla_z__21 (- N 1))))
                              (=> (and (<= 0 tla_z__21) (<= tla_z__21 (- N 1)))
                                  (= (select pc__dom tla_z__21) true)))))
                   (forall ((tla_z__21 Int))
                     (=> (and true
                              (and (<= 0 tla_z__21) (<= tla_z__21 (- N 1))))
                         (or (= (select pc__map tla_z__21) 0)
                             (= (select pc__map tla_z__21) 1)
                             (= (select pc__map tla_z__21) 2)
                             (= (select pc__map tla_z__21) 3))))
                   (forall ((tla_z__21 Int))
                     (=> (not (= (select pc__dom tla_z__21) true))
                         (= (select pc__map tla_z__21) 0)))
                   (forall ((tla_i__22 Int))
                     (=> (and true
                              (and (<= 0 tla_i__22) (<= tla_i__22 (- N 1))))
                         (=> (or (= (select pc__map tla_i__22) 2)
                                 (= (select pc__map tla_i__22) 3))
                             (= (select x__map tla_i__22)
                                (store ((as const (Array Int Bool)) false)
                                       1
                                       true)))))
                   (or (exists ((tla_i__23 Int))
                         (and (and true
                                   (and (<= 0 tla_i__23) (<= tla_i__23 (- N 1))))
                              (not (= (select pc__map tla_i__23) 3))))
                       (exists ((tla_i__24 Int))
                         (and (and true
                                   (and (<= 0 tla_i__24) (<= tla_i__24 (- N 1))))
                              (= (select y__map tla_i__24) 1))))
                   (Inv N x__dom x__map y__dom y__map pc__dom pc__map)
                   (forall ((tla_self__4__1 Int))
                     (=> (and (and true
                                   (and (<= 0 tla_self__4__1)
                                        (<= tla_self__4__1 (- N 1))))
                              (= (select pc__map tla_self__4__1) 0))
                         (Inv N
                              x__dom
                              (ite (select x__dom tla_self__4__1)
                                   (store x__map
                                          tla_self__4__1
                                          (store (store ((as const
                                                             (Array Int Bool))
                                                          false)
                                                        0
                                                        true)
                                                 1
                                                 true))
                                   x__map)
                              y__dom
                              y__map
                              pc__dom
                              (ite (select pc__dom tla_self__4__1)
                                   (store pc__map tla_self__4__1 1)
                                   pc__map))))
                   (forall ((tla_self__4__2 Int))
                     (=> (and (and true
                                   (and (<= 0 tla_self__4__2)
                                        (<= tla_self__4__2 (- N 1))))
                              (= (select pc__map tla_self__4__2) 1))
                         (Inv N
                              x__dom
                              (ite (select x__dom tla_self__4__2)
                                   (store x__map
                                          tla_self__4__2
                                          (store ((as const (Array Int Bool))
                                                   false)
                                                 1
                                                 true))
                                   x__map)
                              y__dom
                              y__map
                              pc__dom
                              (ite (select pc__dom tla_self__4__2)
                                   (store pc__map tla_self__4__2 2)
                                   pc__map))))
                   (forall ((tla_self__4__3 Int) (tla_v__5__4 Int))
                     (=> (and true
                              (<= 0 tla_self__4__3)
                              (<= tla_self__4__3 (- N 1))
                              true
                              (= (select (select x__map
                                                 (ite (and (< N 0)
                                                           (not (= (mod (- tla_self__4__3
                                                                           1)
                                                                        N)
                                                                   0)))
                                                      (+ (mod (- tla_self__4__3
                                                                 1)
                                                              N)
                                                         N)
                                                      (mod (- tla_self__4__3 1)
                                                           N)))
                                         tla_v__5__4)
                                 true)
                              (= (select pc__map tla_self__4__3) 2))
                         (Inv N
                              x__dom
                              x__map
                              y__dom
                              (ite (select y__dom tla_self__4__3)
                                   (store y__map tla_self__4__3 tla_v__5__4)
                                   y__map)
                              pc__dom
                              (ite (select pc__dom tla_self__4__3)
                                   (store pc__map tla_self__4__3 3)
                                   pc__map))))
                   (=> (forall ((tla_self__6__5 Int))
                         (=> (and true
                                  (and (<= 0 tla_self__6__5)
                                       (<= tla_self__6__5 (- N 1))))
                             (= (select pc__map tla_self__6__5) 3)))
                       (Inv N x__dom x__map y__dom y__map pc__dom pc__map))))))))
(set-info :candidates (Inv ((N Int) (x__dom (Array Int Bool)) (x__map (Array Int (Array Int Bool))) (y__dom (Array Int Bool)) (y__map (Array Int Int)) (pc__dom (Array Int Bool)) (pc__map (Array Int Int))) ((=> (forall ((tla_i__12 Int))
      (=> (and true (<= 0 tla_i__12) (<= tla_i__12 (- N 1)))
          (= (select pc__map tla_i__12) 3)))
    (exists ((tla_i__13 Int))
      (and (and true (<= 0 tla_i__13) (<= tla_i__13 (- N 1)))
           (= (select y__map tla_i__13) 1)))) (forall ((tla_z__14 Int))
  (=> true
      (and (=> (= (select x__dom tla_z__14) true)
               (and (<= 0 tla_z__14) (<= tla_z__14 (- N 1))))
           (=> (and (<= 0 tla_z__14) (<= tla_z__14 (- N 1)))
               (= (select x__dom tla_z__14) true))))) (forall ((tla_z__14 Int))
  (=> (and true (<= 0 tla_z__14) (<= tla_z__14 (- N 1)))
      (and (forall ((tla_z__15 Int))
             (=> (and true
                      (= (select (select x__map tla_z__14) tla_z__15) true))
                 (or (= tla_z__15 0) (= tla_z__15 1))))
           (not (= (select x__map tla_z__14)
                   ((as const (Array Int Bool)) false)))))) (forall ((tla_z__14 Int))
  (=> (not (= (select x__dom tla_z__14) true))
      (= (select x__map tla_z__14) ((as const (Array Int Bool)) false)))) (forall ((tla_z__16 Int))
  (=> true
      (and (=> (= (select y__dom tla_z__16) true)
               (and (<= 0 tla_z__16) (<= tla_z__16 (- N 1))))
           (=> (and (<= 0 tla_z__16) (<= tla_z__16 (- N 1)))
               (= (select y__dom tla_z__16) true))))) (forall ((tla_z__16 Int))
  (=> (and true (<= 0 tla_z__16) (<= tla_z__16 (- N 1)))
      (or (= (select y__map tla_z__16) 0) (= (select y__map tla_z__16) 1)))) (forall ((tla_z__16 Int))
  (=> (not (= (select y__dom tla_z__16) true)) (= (select y__map tla_z__16) 0))) (forall ((tla_z__17 Int))
  (=> true
      (and (=> (= (select pc__dom tla_z__17) true)
               (and (<= 0 tla_z__17) (<= tla_z__17 (- N 1))))
           (=> (and (<= 0 tla_z__17) (<= tla_z__17 (- N 1)))
               (= (select pc__dom tla_z__17) true))))) (forall ((tla_z__17 Int))
  (=> (and true (<= 0 tla_z__17) (<= tla_z__17 (- N 1)))
      (or (= (select pc__map tla_z__17) 0)
          (= (select pc__map tla_z__17) 1)
          (= (select pc__map tla_z__17) 2)
          (= (select pc__map tla_z__17) 3)))) (forall ((tla_z__17 Int))
  (=> (not (= (select pc__dom tla_z__17) true))
      (= (select pc__map tla_z__17) 0))) (forall ((tla_z__18 Int))
  (=> true
      (and (=> (= (select x__dom tla_z__18) true)
               (and (<= 0 tla_z__18) (<= tla_z__18 (- N 1))))
           (=> (and (<= 0 tla_z__18) (<= tla_z__18 (- N 1)))
               (= (select x__dom tla_z__18) true))))) (forall ((tla_z__18 Int))
  (=> (and true (<= 0 tla_z__18) (<= tla_z__18 (- N 1)))
      (and (forall ((tla_z__19 Int))
             (=> (and true
                      (= (select (select x__map tla_z__18) tla_z__19) true))
                 (or (= tla_z__19 0) (= tla_z__19 1))))
           (not (= (select x__map tla_z__18)
                   ((as const (Array Int Bool)) false)))))) (forall ((tla_z__18 Int))
  (=> (not (= (select x__dom tla_z__18) true))
      (= (select x__map tla_z__18) ((as const (Array Int Bool)) false)))) (forall ((tla_z__20 Int))
  (=> true
      (and (=> (= (select y__dom tla_z__20) true)
               (and (<= 0 tla_z__20) (<= tla_z__20 (- N 1))))
           (=> (and (<= 0 tla_z__20) (<= tla_z__20 (- N 1)))
               (= (select y__dom tla_z__20) true))))) (forall ((tla_z__20 Int))
  (=> (and true (<= 0 tla_z__20) (<= tla_z__20 (- N 1)))
      (or (= (select y__map tla_z__20) 0) (= (select y__map tla_z__20) 1)))) (forall ((tla_z__20 Int))
  (=> (not (= (select y__dom tla_z__20) true)) (= (select y__map tla_z__20) 0))) (forall ((tla_z__21 Int))
  (=> true
      (and (=> (= (select pc__dom tla_z__21) true)
               (and (<= 0 tla_z__21) (<= tla_z__21 (- N 1))))
           (=> (and (<= 0 tla_z__21) (<= tla_z__21 (- N 1)))
               (= (select pc__dom tla_z__21) true))))) (forall ((tla_z__21 Int))
  (=> (and true (<= 0 tla_z__21) (<= tla_z__21 (- N 1)))
      (or (= (select pc__map tla_z__21) 0)
          (= (select pc__map tla_z__21) 1)
          (= (select pc__map tla_z__21) 2)
          (= (select pc__map tla_z__21) 3)))) (forall ((tla_z__21 Int))
  (=> (not (= (select pc__dom tla_z__21) true))
      (= (select pc__map tla_z__21) 0))) (forall ((tla_i__22 Int))
  (=> (and true (<= 0 tla_i__22) (<= tla_i__22 (- N 1)))
      (=> (or (= (select pc__map tla_i__22) 2) (= (select pc__map tla_i__22) 3))
          (= (select x__map tla_i__22)
             (store ((as const (Array Int Bool)) false) 1 true))))) (or (exists ((tla_i__23 Int))
      (and (and true (<= 0 tla_i__23) (<= tla_i__23 (- N 1)))
           (not (= (select pc__map tla_i__23) 3))))
    (exists ((tla_i__24 Int))
      (and (and true (<= 0 tla_i__24) (<= tla_i__24 (- N 1)))
           (= (select y__map tla_i__24) 1)))))))
(check-sat)
