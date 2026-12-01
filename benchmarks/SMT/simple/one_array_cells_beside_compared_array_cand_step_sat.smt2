; A counterexample query of a candidate invariant of lock_mutex (TLA+, LockHeld) that states a
; universal over two cells of one integer array, for a clause whose guard compares a Boolean array with a
; constant array.  Satisfiable (a constant integer array is a model); Z3 5.1.0 leaves it undecided at 5 s as
; arrays, and decides it at once with the integer array as a function.
(set-logic ALL)
(declare-fun x2__separator__1i>>int () (Array Int Int))
(declare-fun x3__separator__1i () Int)
(declare-fun x0__separator__1i>>bool () (Array Int Bool))
(declare-fun x1__separator__1b () Bool)
(assert (let ((a!1 (forall ((|#tvar31387| Int) (|#tvar31388| Int))
             (let ((a!1 (not (= 0
                                (- 1
                                   (select x2__separator__1i>>int |#tvar31388|))))))
             (let ((a!2 (and (>= (select x2__separator__1i>>int |#tvar31387|)
                                 (select x2__separator__1i>>int |#tvar31388|))
                             a!1
                             (> 0
                                (+ (- 1)
                                   (select x2__separator__1i>>int |#tvar31388|)))
                             (<= 0
                                 (- (select x2__separator__1i>>int |#tvar31388|)))
                             (= 0 (select x2__separator__1i>>int |#tvar31388|))
                             (> |#tvar31387|
                                (select x2__separator__1i>>int |#tvar31388|))
                             (> |#tvar31387| 0))))
               (or (> 0 (+ (- 1) (select x2__separator__1i>>int |#tvar31387|)))
                   a!2))))))
  (and (= 0 (select x2__separator__1i>>int x3__separator__1i))
       (not (= false (select x0__separator__1i>>bool x3__separator__1i)))
       (not (= x1__separator__1b true))
       (not (= x0__separator__1i>>bool ((as const (Array Int Bool)) false)))
       (exists ((|#tvar31396| Int) (|#tvar31397| Int))
         (let ((a!1 (<= 0
                        (+ (- 1)
                           (select (store x2__separator__1i>>int
                                          x3__separator__1i
                                          1)
                                   |#tvar31396|))))
               (a!2 (= 0
                       (- 1
                          (select (store x2__separator__1i>>int
                                         x3__separator__1i
                                         1)
                                  |#tvar31397|))))
               (a!3 (<= 0
                        (+ (- 1)
                           (select (store x2__separator__1i>>int
                                          x3__separator__1i
                                          1)
                                   |#tvar31397|))))
               (a!4 (> 0
                       (- (select (store x2__separator__1i>>int
                                         x3__separator__1i
                                         1)
                                  |#tvar31397|))))
               (a!5 (not (= 0
                            (select (store x2__separator__1i>>int
                                           x3__separator__1i
                                           1)
                                    |#tvar31397|)))))
         (let ((a!6 (or (< (select (store x2__separator__1i>>int
                                          x3__separator__1i
                                          1)
                                   |#tvar31396|)
                           (select (store x2__separator__1i>>int
                                          x3__separator__1i
                                          1)
                                   |#tvar31397|))
                        a!2
                        a!3
                        a!4
                        a!5
                        (<= |#tvar31396|
                            (select (store x2__separator__1i>>int
                                           x3__separator__1i
                                           1)
                                    |#tvar31397|))
                        (<= |#tvar31396| 0))))
           (and a!1 a!6))))
       a!1)))
(check-sat)
