; Beyene, Chaudhuri, Popeea, Rybalchenko, "A constraint-based approach to solving games on infinite graphs", POPL 2014,
; https://doi.org/10.1145/2535838.2535860: the game of benchmarks/muCLP/popl2014_games/synth_synchronization_suspect_only_valid.hes (whose header
; says which game and how it is read), printed by main.exe's Printer with muclp_format UCHC (lib/muCLP/toChc.ml).
; expected: sat
; UCHC form of a muCLP query: satisfiable iff the query is valid
(set-logic HORN)
(declare-fun S (Int Int Int Int Int Int Int Int Int Int Int) Bool)
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (not (= |#tvar6| 6))
           (= |#tvar6| 2)
           (= |#tvar15| 4)
           (= |#tvar12| 1)
           (S |#tvar6|
              6
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              4
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (not (= |#tvar6| 5))
           (= |#tvar15| 4)
           (= |#tvar12| 1)
           (or (>= |#tvar6| 3) (<= |#tvar6| 0))
           (S |#tvar6|
              5
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              4
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (not (= |#tvar6| 3))
           (= |#tvar6| 1)
           (= |#tvar15| 4)
           (= |#tvar12| 1)
           (S |#tvar6|
              3
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              4
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (not (= |#tvar6| |#tvar7|))
           (= |#tvar16| 4)
           (= |#tvar12| 2)
           (S |#tvar6|
              |#tvar7|
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              4
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar6| 2)
           (= |#tvar15| 3)
           (= |#tvar12| 1)
           (S |#tvar6|
              6
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              3
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar6| 2)
           (= |#tvar15| 2)
           (= |#tvar12| 1)
           (S |#tvar6|
              6
              |#tvar8|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              2
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar6| 1)
           (= |#tvar15| 3)
           (= |#tvar12| 1)
           (S |#tvar6|
              3
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              3
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar6| 1)
           (= |#tvar15| 2)
           (= |#tvar12| 1)
           (S |#tvar6|
              3
              |#tvar8|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              2
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar15| 3)
           (= |#tvar12| 1)
           (or (>= |#tvar6| 3) (<= |#tvar6| 0))
           (S |#tvar6|
              5
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              3
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar15| 2)
           (= |#tvar12| 1)
           (or (>= |#tvar6| 3) (<= |#tvar6| 0))
           (S |#tvar6|
              5
              |#tvar8|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              2
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (not (= |#tvar7| |#tvar8|))
           (= |#tvar12| 3)
           (S |#tvar6|
              |#tvar7|
              |#tvar8|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              4
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar16| 3)
           (= |#tvar12| 2)
           (S |#tvar6|
              |#tvar7|
              |#tvar6|
              |#tvar9|
              |#tvar10|
              |#tvar11|
              3
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar14| 3)
           (= |#tvar11| 1)
           (S |#tvar6|
              |#tvar7|
              |#tvar8|
              (+ |#tvar9| 2)
              |#tvar10|
              3
              |#tvar12|
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar14| 2)
           (= |#tvar11| 1)
           (S |#tvar6|
              |#tvar7|
              |#tvar8|
              (+ |#tvar9| 1)
              |#tvar10|
              2
              |#tvar12|
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar13| 3)
           (= |#tvar10| 1)
           (S (+ |#tvar6| (* 2 |#tvar9|))
              |#tvar7|
              |#tvar8|
              |#tvar9|
              3
              |#tvar11|
              |#tvar12|
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar13| 2)
           (= |#tvar10| 1)
           (S (+ |#tvar6| |#tvar9|)
              |#tvar7|
              |#tvar8|
              |#tvar9|
              2
              |#tvar11|
              |#tvar12|
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar7| |#tvar8|) (= |#tvar12| 3))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar11| 2)
           (S |#tvar6|
              |#tvar7|
              |#tvar8|
              (+ |#tvar9| 1)
              |#tvar10|
              3
              |#tvar12|
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar6| Int)
         (|#tvar7| Int)
         (|#tvar8| Int)
         (|#tvar9| Int)
         (|#tvar10| Int)
         (|#tvar11| Int)
         (|#tvar12| Int)
         (|#tvar13| Int)
         (|#tvar14| Int)
         (|#tvar15| Int)
         (|#tvar16| Int))
  (=> (and (= |#tvar10| 2)
           (S (+ |#tvar6| |#tvar9|)
              |#tvar7|
              |#tvar8|
              |#tvar9|
              3
              |#tvar11|
              |#tvar12|
              |#tvar13|
              |#tvar14|
              |#tvar15|
              |#tvar16|))
      (S |#tvar6|
         |#tvar7|
         |#tvar8|
         |#tvar9|
         |#tvar10|
         |#tvar11|
         |#tvar12|
         |#tvar13|
         |#tvar14|
         |#tvar15|
         |#tvar16|))))
(assert (forall ((|#tvar17| Int) (|#tvar18| Int))
  (=> (forall ((|#tvar0| Int) (|#tvar1| Int) (|#tvar2| Int) (|#tvar3| Int))
        (or (> |#tvar3| 4)
            (< |#tvar3| 3)
            (> |#tvar2| 4)
            (< |#tvar2| 2)
            (> |#tvar1| 3)
            (< |#tvar1| 2)
            (> |#tvar0| 3)
            (< |#tvar0| 2)
            (S 0
               |#tvar17|
               |#tvar18|
               0
               1
               1
               1
               |#tvar0|
               |#tvar1|
               |#tvar2|
               |#tvar3|)))
      false)))
(check-sat)
