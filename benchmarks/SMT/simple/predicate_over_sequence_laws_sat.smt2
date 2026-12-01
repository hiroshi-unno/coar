; A counterexample question of the shape a candidate for an iterator problem asks: an unknown relation q over
; (start, produced sequence, end), here a free array read only through its cells, constrained by the problem's
; laws as universals over sequences -- a sequence is a pair of an array of cells and a length -- and a ground
; premise about one sequence.  Satisfiable: q true everywhere is a model.  The universals range over a sort
; that holds an array; with q restricted to the sequence's length, the sequences eliminated and the arrays
; with them, the question is first-order.  Z3 5.1.0 decides this small instance as written as well (sat); the
; file exercises every rule of the length-restricting rewrite and the read-back of its model.
(set-logic ALL)
(declare-datatypes ((IntSeq 0)) (((seq (seq_cells (Array Int Int)) (seq_len Int)))))
(declare-fun q () (Array Int (Array IntSeq (Array Int Bool))))
(declare-fun x0 () Int)
(declare-fun y0 () Int)
(declare-fun s0 () IntSeq)
; the empty sequence relates a start to itself
(assert (forall ((x Int) (s IntSeq)) (=> (= (seq_len s) 0) (select (select (select q x) s) x))))
; the push law: pushing e onto s advances the end by one
(assert (forall ((x Int) (y Int) (s IntSeq) (e Int) (t IntSeq))
  (=> (and (= t (seq (store (seq_cells s) (seq_len s) e) (+ (seq_len s) 1)))
           (select (select (select q x) s) y))
      (select (select (select q x) t) (+ y 1)))))
; a nonempty sequence whose first cell is the start relates the start to itself
(assert (forall ((x Int) (s IntSeq))
  (=> (and (> (seq_len s) 0) (= (select (seq_cells s) 0) x)) (select (select (select q x) s) x))))
; the ground premise
(assert (select (select (select q x0) s0) y0))
(assert (= (seq_len s0) 1))
(assert (= (select (seq_cells s0) 0) 7))
(assert (> y0 (+ x0 5)))
(check-sat)
