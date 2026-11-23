; Beyene, Chaudhuri, Popeea, Rybalchenko, "A constraint-based approach to solving games on infinite graphs", POPL 2014,
; https://doi.org/10.1145/2535838.2535860: the game of benchmarks/muCLP/popl2014_games/repair_critical_suspect_only_valid.hes (whose header
; says which game and how it is read), printed by main.exe's Printer with muclp_format UCHC (lib/muCLP/toChc.ml).
; expected: sat
; UCHC form of a muCLP query: satisfiable iff the query is valid
(set-logic HORN)
(declare-fun S (Int Int Int Int Int Int Int Int) Bool)
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 6)
           (= |#tvar5| 0)
           (= |#tvar3| 1)
           (S |#tvar0|
              |#tvar1|
              |#tvar2|
              |#tvar3|
              |#tvar4|
              |#tvar5|
              |#tvar6|
              |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 3)
           (= |#tvar2| 0)
           (= |#tvar0| 1)
           (S |#tvar0|
              |#tvar1|
              |#tvar2|
              |#tvar3|
              |#tvar4|
              |#tvar5|
              |#tvar6|
              |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 7)
           (= |#tvar5| 1)
           (= |#tvar4| 1)
           (S |#tvar0|
              |#tvar1|
              |#tvar2|
              |#tvar3|
              |#tvar4|
              |#tvar5|
              |#tvar6|
              |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 3)
           (= |#tvar2| 1)
           (= |#tvar1| 1)
           (S |#tvar0|
              |#tvar1|
              |#tvar2|
              |#tvar3|
              |#tvar4|
              |#tvar5|
              |#tvar6|
              |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 6)
           (or (= |#tvar5| 1) (= |#tvar3| 0))
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| |#tvar6| 7))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 3)
           (or (= |#tvar2| 1) (= |#tvar0| 0))
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| |#tvar6| 4))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 7)
           (or (= |#tvar5| 0) (= |#tvar4| 0))
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| 8 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 5)
           (= |#tvar2| 1)
           (S |#tvar0| |#tvar1| |#tvar2| 1 |#tvar4| |#tvar5| 6 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 5)
           (= |#tvar2| 1)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| 9 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 3)
           (or (= |#tvar2| 0) (= |#tvar1| 0))
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| 4 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 9)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| |#tvar6| 1))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 8)
           (S |#tvar0| 0 |#tvar2| |#tvar3| |#tvar4| |#tvar5| |#tvar6| 9))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 7) (= |#tvar6| 8))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 7)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| 0 |#tvar5| |#tvar6| 8))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 5)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| 0 |#tvar6| 6))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 4) (= |#tvar6| 4))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 4)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| 1 |#tvar5| |#tvar6| 5))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 2)
           (S |#tvar0| |#tvar1| 0 |#tvar3| |#tvar4| |#tvar5| |#tvar6| 3))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar7| 1)
           (S |#tvar0| 1 |#tvar2| |#tvar3| |#tvar4| |#tvar5| |#tvar6| 2))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 9)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| 1 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 8)
           (S |#tvar0| |#tvar1| |#tvar2| 0 |#tvar4| |#tvar5| 9 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 6)
           (S |#tvar0| |#tvar1| |#tvar2| |#tvar3| |#tvar4| 1 7 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 4)
           (S 0 |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| 5 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 2)
           (forall ((|#tvar8| Int))
             (or (> |#tvar8| 1)
                 (< |#tvar8| 0)
                 (S |#tvar0|
                    |#tvar1|
                    |#tvar8|
                    |#tvar3|
                    |#tvar4|
                    |#tvar5|
                    3
                    |#tvar7|))))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (forall ((|#tvar0| Int)
         (|#tvar1| Int)
         (|#tvar2| Int)
         (|#tvar3| Int)
         (|#tvar4| Int)
         (|#tvar5| Int)
         (|#tvar6| Int)
         (|#tvar7| Int))
  (=> (and (= |#tvar6| 1)
           (S 1 |#tvar1| |#tvar2| |#tvar3| |#tvar4| |#tvar5| 2 |#tvar7|))
      (S |#tvar0|
         |#tvar1|
         |#tvar2|
         |#tvar3|
         |#tvar4|
         |#tvar5|
         |#tvar6|
         |#tvar7|))))
(assert (=> (S 0 0 0 0 0 0 1 1) false))
(check-sat)
