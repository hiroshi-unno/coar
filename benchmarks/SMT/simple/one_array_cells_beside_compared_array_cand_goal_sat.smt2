; A counterexample query of a candidate invariant of lock_mutex (TLA+, LockHeld) that states a
; universal over two cells of one integer array, for a clause whose guard compares a Boolean array with a
; constant array.  Satisfiable (a constant integer array is a model); Z3 5.1.0 leaves it undecided at 5 s as
; arrays, and decides it at once with the integer array as a function.
(set-logic ALL)
(declare-fun x2__separator__1i>>int () (Array Int Int))
(declare-fun x0__separator__1i>>bool () (Array Int Bool))
(declare-fun x1__separator__1b () Bool)
(declare-fun x3__separator__1i () Int)
(assert (let ((a!1 (forall ((|#tvar104453| Int) (|#tvar104454| Int))
             (let ((a!1 (not (= 0
                                (- 1
                                   (select x2__separator__1i>>int |#tvar104453|))))))
             (let ((a!2 (and (<= (select x2__separator__1i>>int |#tvar104453|)
                                 (select x2__separator__1i>>int |#tvar104454|))
                             a!1
                             (> 0
                                (+ (- 1)
                                   (select x2__separator__1i>>int |#tvar104453|)))
                             (<= 0
                                 (- (select x2__separator__1i>>int
                                            |#tvar104453|)))
                             (= 0 (select x2__separator__1i>>int |#tvar104453|))
                             (> |#tvar104454|
                                (select x2__separator__1i>>int |#tvar104453|))
                             (> |#tvar104454| 0))))
               (or (>= (select x2__separator__1i>>int |#tvar104453|)
                       (select x2__separator__1i>>int |#tvar104454|))
                   a!2
                   (and (>= (select x2__separator__1i>>int |#tvar104453|)
                            (select x2__separator__1i>>int |#tvar104454|))
                        (>= |#tvar104454|
                            (select x2__separator__1i>>int |#tvar104453|))
                        (>= |#tvar104454| 0))))))))
  (and (= 0 (- 1 (select x2__separator__1i>>int x3__separator__1i)))
       (not (= false (select x0__separator__1i>>bool x3__separator__1i)))
       (not (= x1__separator__1b true))
       (not (= x0__separator__1i>>bool ((as const (Array Int Bool)) false)))
       a!1)))
(check-sat)
