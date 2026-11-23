; A system in Z3's fixedpoint (Datalog) format whose query carries output options, as FreqHorn's benchmarks
; write it.  `:print-certificate` and `:print-answer` only say what Z3 prints after its verdict, so the
; question is the bare `(query fail)`: x counts from 0 to 10, and fail (x > 10 at the loop) is unreachable.
(declare-rel inv (Int))
(declare-rel fail ())
(declare-var x Int)
(declare-var x1 Int)
(rule (=> (= x 0) (inv x)))
(rule (=> (and (inv x) (< x 10) (= x1 (+ x 1))) (inv x1)))
(rule (=> (and (inv x) (> x 10)) fail))
(query fail :print-certificate true :print-answer true)
