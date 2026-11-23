; The counterpart of datalog_query_print_certificate_option_sat.smt2: the same loop reaches x = 10, so fail
; (x >= 10 at the loop) is reachable and the system has no solution.  The query's output option is dropped
; by the reader; an engine or transformation option would still be refused.
(declare-rel inv (Int))
(declare-rel fail ())
(declare-var x Int)
(declare-var x1 Int)
(rule (=> (= x 0) (inv x)))
(rule (=> (and (inv x) (< x 10) (= x1 (+ x 1))) (inv x1)))
(rule (=> (and (inv x) (>= x 10)) fail))
(query fail :print_certificate true)
