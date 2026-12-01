; A question that restricting a predicate over sequences to their length cannot decide: q holds at one
; sequence and fails at another of the same length.  Satisfiable (the two sequences differ in a cell, so q
; can tell them apart), while every q that reads only the length is refuted.  The length-restricted attempt
; must answer unsat here and the question must then be asked as it is.
(set-logic ALL)
(declare-datatypes ((IntSeq 0)) (((seq (seq_cells (Array Int Int)) (seq_len Int)))))
(declare-fun q () (Array IntSeq Bool))
(declare-fun s () IntSeq)
(declare-fun t () IntSeq)
(assert (select q s))
(assert (not (select q t)))
(assert (= (seq_len s) (seq_len t)))
(assert (not (= (select (seq_cells s) 0) (select (seq_cells t) 0))))
(check-sat)
