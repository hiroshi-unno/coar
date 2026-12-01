; The problem "LoopInvariant" of the TLA+ specification benchmarks/TLA/examples/CoffeeCan.tla,
; as the TLA+ frontend builds it (main.exe -p tla), in the SMT-LIB2 fixpoint form.
(set-logic ALL)
(declare-datatypes ((|tla_dt1| 0)) (((tla_dt1_mk (tla_dt1_black_val Int) (tla_dt1_white_val Int)))))
(declare-fun Inv (Int |tla_dt1|) Bool)
(declare-fun nu () Bool)
(assert (forall ((MaxBeanCount Int))
  (=> (and (>= MaxBeanCount 0) (>= MaxBeanCount 1))
      (forall ((tla_can_next__1 |tla_dt1|))
        (=> (and true
                 (<= 0 (tla_dt1_black_val tla_can_next__1))
                 (<= (tla_dt1_black_val tla_can_next__1) MaxBeanCount)
                 (<= 0 (tla_dt1_white_val tla_can_next__1))
                 (<= (tla_dt1_white_val tla_can_next__1) MaxBeanCount)
                 (<= 1
                     (+ (tla_dt1_black_val tla_can_next__1)
                        (tla_dt1_white_val tla_can_next__1)))
                 (<= (+ (tla_dt1_black_val tla_can_next__1)
                        (tla_dt1_white_val tla_can_next__1))
                     MaxBeanCount))
            (Inv MaxBeanCount tla_can_next__1))))))
(assert (and nu
     (forall ((MaxBeanCount Int)
              (can |tla_dt1|))
       (= (Inv MaxBeanCount can)
          (=> (and (>= MaxBeanCount 0) (>= MaxBeanCount 1))
              (and (=> (and (> (+ (tla_dt1_black_val can)
                                  (tla_dt1_white_val can))
                               1)
                            (>= (tla_dt1_white_val can) 2))
                       (or (and (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                (tla_dt1_mk (tla_dt1_black_val
                                                                              (tla_dt1_mk (+ (tla_dt1_black_val
                                                                                               can)
                                                                                             1)
                                                                                          (tla_dt1_white_val
                                                                                            can)))
                                                                            (- (tla_dt1_white_val
                                                                                 can)
                                                                               2)))
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val
                                                      (tla_dt1_mk (tla_dt1_black_val
                                                                    (tla_dt1_mk (+ (tla_dt1_black_val
                                                                                     can)
                                                                                   1)
                                                                                (tla_dt1_white_val
                                                                                  can)))
                                                                  (- (tla_dt1_white_val
                                                                       can)
                                                                     2)))
                                                    2)
                                               2)
                                            (mod (tla_dt1_white_val
                                                   (tla_dt1_mk (tla_dt1_black_val
                                                                 (tla_dt1_mk (+ (tla_dt1_black_val
                                                                                  can)
                                                                                1)
                                                                             (tla_dt1_white_val
                                                                               can)))
                                                               (- (tla_dt1_white_val
                                                                    can)
                                                                  2)))
                                                 2))
                                       0))
                                (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                (tla_dt1_mk (tla_dt1_black_val
                                                                              (tla_dt1_mk (+ (tla_dt1_black_val
                                                                                               can)
                                                                                             1)
                                                                                          (tla_dt1_white_val
                                                                                            can)))
                                                                            (- (tla_dt1_white_val
                                                                                 can)
                                                                               2)))
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val
                                                      (tla_dt1_mk (tla_dt1_black_val
                                                                    (tla_dt1_mk (+ (tla_dt1_black_val
                                                                                     can)
                                                                                   1)
                                                                                (tla_dt1_white_val
                                                                                  can)))
                                                                  (- (tla_dt1_white_val
                                                                       can)
                                                                     2)))
                                                    2)
                                               2)
                                            (mod (tla_dt1_white_val
                                                   (tla_dt1_mk (tla_dt1_black_val
                                                                 (tla_dt1_mk (+ (tla_dt1_black_val
                                                                                  can)
                                                                                1)
                                                                             (tla_dt1_white_val
                                                                               can)))
                                                               (- (tla_dt1_white_val
                                                                    can)
                                                                  2)))
                                                 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)))
                           (not (not (= (tla_dt1_mk (tla_dt1_black_val
                                                      (tla_dt1_mk (+ (tla_dt1_black_val
                                                                       can)
                                                                     1)
                                                                  (tla_dt1_white_val
                                                                    can)))
                                                    (- (tla_dt1_white_val can)
                                                       2))
                                        can)))))
                   (=> (and (> (+ (tla_dt1_black_val can)
                                  (tla_dt1_white_val can))
                               1)
                            (>= (tla_dt1_black_val can) 2))
                       (or (and (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                (tla_dt1_mk (- (tla_dt1_black_val
                                                                                 can)
                                                                               1)
                                                                            (tla_dt1_white_val
                                                                              can)))
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val
                                                      (tla_dt1_mk (- (tla_dt1_black_val
                                                                       can)
                                                                     1)
                                                                  (tla_dt1_white_val
                                                                    can)))
                                                    2)
                                               2)
                                            (mod (tla_dt1_white_val
                                                   (tla_dt1_mk (- (tla_dt1_black_val
                                                                    can)
                                                                  1)
                                                               (tla_dt1_white_val
                                                                 can)))
                                                 2))
                                       0))
                                (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                (tla_dt1_mk (- (tla_dt1_black_val
                                                                                 can)
                                                                               1)
                                                                            (tla_dt1_white_val
                                                                              can)))
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val
                                                      (tla_dt1_mk (- (tla_dt1_black_val
                                                                       can)
                                                                     1)
                                                                  (tla_dt1_white_val
                                                                    can)))
                                                    2)
                                               2)
                                            (mod (tla_dt1_white_val
                                                   (tla_dt1_mk (- (tla_dt1_black_val
                                                                    can)
                                                                  1)
                                                               (tla_dt1_white_val
                                                                 can)))
                                                 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)))
                           (not (not (= (tla_dt1_mk (- (tla_dt1_black_val can)
                                                       1)
                                                    (tla_dt1_white_val can))
                                        can)))))
                   (=> (and (> (+ (tla_dt1_black_val can)
                                  (tla_dt1_white_val can))
                               1)
                            (>= (tla_dt1_black_val can) 1)
                            (>= (tla_dt1_white_val can) 1))
                       (or (and (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                (tla_dt1_mk (- (tla_dt1_black_val
                                                                                 can)
                                                                               1)
                                                                            (tla_dt1_white_val
                                                                              can)))
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val
                                                      (tla_dt1_mk (- (tla_dt1_black_val
                                                                       can)
                                                                     1)
                                                                  (tla_dt1_white_val
                                                                    can)))
                                                    2)
                                               2)
                                            (mod (tla_dt1_white_val
                                                   (tla_dt1_mk (- (tla_dt1_black_val
                                                                    can)
                                                                  1)
                                                               (tla_dt1_white_val
                                                                 can)))
                                                 2))
                                       0))
                                (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                (tla_dt1_mk (- (tla_dt1_black_val
                                                                                 can)
                                                                               1)
                                                                            (tla_dt1_white_val
                                                                              can)))
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val
                                                      (tla_dt1_mk (- (tla_dt1_black_val
                                                                       can)
                                                                     1)
                                                                  (tla_dt1_white_val
                                                                    can)))
                                                    2)
                                               2)
                                            (mod (tla_dt1_white_val
                                                   (tla_dt1_mk (- (tla_dt1_black_val
                                                                    can)
                                                                  1)
                                                               (tla_dt1_white_val
                                                                 can)))
                                                 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)))
                           (not (not (= (tla_dt1_mk (- (tla_dt1_black_val can)
                                                       1)
                                                    (tla_dt1_white_val can))
                                        can)))))
                   (=> (= (+ (tla_dt1_black_val can) (tla_dt1_white_val can)) 1)
                       (or (and (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0))
                                (=> (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)
                                    (= (ite (and (< 2 0)
                                                 (not (= (mod (tla_dt1_white_val
                                                                can)
                                                              2)
                                                         0)))
                                            (+ (mod (tla_dt1_white_val can) 2)
                                               2)
                                            (mod (tla_dt1_white_val can) 2))
                                       0)))
                           (not (not (= can can)))))
                   (Inv MaxBeanCount can)
                   (=> (and (> (+ (tla_dt1_black_val can)
                                  (tla_dt1_white_val can))
                               1)
                            (>= (tla_dt1_white_val can) 2))
                       (Inv MaxBeanCount
                            (tla_dt1_mk (tla_dt1_black_val
                                          (tla_dt1_mk (+ (tla_dt1_black_val can)
                                                         1)
                                                      (tla_dt1_white_val can)))
                                        (- (tla_dt1_white_val can) 2))))
                   (=> (and (> (+ (tla_dt1_black_val can)
                                  (tla_dt1_white_val can))
                               1)
                            (>= (tla_dt1_black_val can) 2))
                       (Inv MaxBeanCount
                            (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                        (tla_dt1_white_val can))))
                   (=> (and (> (+ (tla_dt1_black_val can)
                                  (tla_dt1_white_val can))
                               1)
                            (>= (tla_dt1_black_val can) 1)
                            (>= (tla_dt1_white_val can) 1))
                       (Inv MaxBeanCount
                            (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                        (tla_dt1_white_val can))))
                   (=> (= (+ (tla_dt1_black_val can) (tla_dt1_white_val can)) 1)
                       (Inv MaxBeanCount can))))))))
(set-info :candidates (Inv ((MaxBeanCount Int) (can |tla_dt1|)) ((<= 0 (tla_dt1_black_val can)) (<= (tla_dt1_black_val can) MaxBeanCount) (<= 0 (tla_dt1_white_val can)) (<= (tla_dt1_white_val can) MaxBeanCount) (=> (and (> (+ (tla_dt1_black_val can) (tla_dt1_white_val can)) 1)
         (>= (tla_dt1_white_val can) 2))
    (or (and (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val
                                             (tla_dt1_mk (tla_dt1_black_val
                                                           (tla_dt1_mk (+ (tla_dt1_black_val
                                                                            can)
                                                                          1)
                                                                       (tla_dt1_white_val
                                                                         can)))
                                                         (- (tla_dt1_white_val
                                                              can)
                                                            2)))
                                           2)
                                      0)))
                         (+ (mod (tla_dt1_white_val
                                   (tla_dt1_mk (tla_dt1_black_val
                                                 (tla_dt1_mk (+ (tla_dt1_black_val
                                                                  can)
                                                                1)
                                                             (tla_dt1_white_val
                                                               can)))
                                               (- (tla_dt1_white_val can) 2)))
                                 2)
                            2)
                         (mod (tla_dt1_white_val
                                (tla_dt1_mk (tla_dt1_black_val
                                              (tla_dt1_mk (+ (tla_dt1_black_val
                                                               can)
                                                             1)
                                                          (tla_dt1_white_val
                                                            can)))
                                            (- (tla_dt1_white_val can) 2)))
                              2))
                    0))
             (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val
                                             (tla_dt1_mk (tla_dt1_black_val
                                                           (tla_dt1_mk (+ (tla_dt1_black_val
                                                                            can)
                                                                          1)
                                                                       (tla_dt1_white_val
                                                                         can)))
                                                         (- (tla_dt1_white_val
                                                              can)
                                                            2)))
                                           2)
                                      0)))
                         (+ (mod (tla_dt1_white_val
                                   (tla_dt1_mk (tla_dt1_black_val
                                                 (tla_dt1_mk (+ (tla_dt1_black_val
                                                                  can)
                                                                1)
                                                             (tla_dt1_white_val
                                                               can)))
                                               (- (tla_dt1_white_val can) 2)))
                                 2)
                            2)
                         (mod (tla_dt1_white_val
                                (tla_dt1_mk (tla_dt1_black_val
                                              (tla_dt1_mk (+ (tla_dt1_black_val
                                                               can)
                                                             1)
                                                          (tla_dt1_white_val
                                                            can)))
                                            (- (tla_dt1_white_val can) 2)))
                              2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)))
        (not (not (= (tla_dt1_mk (tla_dt1_black_val
                                   (tla_dt1_mk (+ (tla_dt1_black_val can) 1)
                                               (tla_dt1_white_val can)))
                                 (- (tla_dt1_white_val can) 2))
                     can))))) (=> (and (> (+ (tla_dt1_black_val can) (tla_dt1_white_val can)) 1)
         (>= (tla_dt1_black_val can) 2))
    (or (and (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val
                                             (tla_dt1_mk (- (tla_dt1_black_val
                                                              can)
                                                            1)
                                                         (tla_dt1_white_val can)))
                                           2)
                                      0)))
                         (+ (mod (tla_dt1_white_val
                                   (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                               (tla_dt1_white_val can)))
                                 2)
                            2)
                         (mod (tla_dt1_white_val
                                (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                            (tla_dt1_white_val can)))
                              2))
                    0))
             (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val
                                             (tla_dt1_mk (- (tla_dt1_black_val
                                                              can)
                                                            1)
                                                         (tla_dt1_white_val can)))
                                           2)
                                      0)))
                         (+ (mod (tla_dt1_white_val
                                   (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                               (tla_dt1_white_val can)))
                                 2)
                            2)
                         (mod (tla_dt1_white_val
                                (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                            (tla_dt1_white_val can)))
                              2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)))
        (not (not (= (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                 (tla_dt1_white_val can))
                     can))))) (=> (and (> (+ (tla_dt1_black_val can) (tla_dt1_white_val can)) 1)
         (>= (tla_dt1_black_val can) 1)
         (>= (tla_dt1_white_val can) 1))
    (or (and (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val
                                             (tla_dt1_mk (- (tla_dt1_black_val
                                                              can)
                                                            1)
                                                         (tla_dt1_white_val can)))
                                           2)
                                      0)))
                         (+ (mod (tla_dt1_white_val
                                   (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                               (tla_dt1_white_val can)))
                                 2)
                            2)
                         (mod (tla_dt1_white_val
                                (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                            (tla_dt1_white_val can)))
                              2))
                    0))
             (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val
                                             (tla_dt1_mk (- (tla_dt1_black_val
                                                              can)
                                                            1)
                                                         (tla_dt1_white_val can)))
                                           2)
                                      0)))
                         (+ (mod (tla_dt1_white_val
                                   (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                               (tla_dt1_white_val can)))
                                 2)
                            2)
                         (mod (tla_dt1_white_val
                                (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                            (tla_dt1_white_val can)))
                              2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)))
        (not (not (= (tla_dt1_mk (- (tla_dt1_black_val can) 1)
                                 (tla_dt1_white_val can))
                     can))))) (=> (= (+ (tla_dt1_black_val can) (tla_dt1_white_val can)) 1)
    (or (and (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0))
             (=> (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)
                 (= (ite (and (< 2 0)
                              (not (= (mod (tla_dt1_white_val can) 2) 0)))
                         (+ (mod (tla_dt1_white_val can) 2) 2)
                         (mod (tla_dt1_white_val can) 2))
                    0)))
        (not (not (= can can))))))))
(check-sat)
