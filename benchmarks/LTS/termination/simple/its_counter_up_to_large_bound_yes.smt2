; An integer transition system in the TermCOMP ITS format (read with -p pltsterm).  The entry picks
; any x >= 0 and the loop counts x up while x < 2^31, so the system terminates: expected answer YES.
; The first check of the terminating side, under the empty ranking, is lost at the first loop step
; (the ranking ranks no step), and the opponent's only move there is the entry value, which it
; already plays; the other side's own check needs a play of 2^31 steps.  The ranking 2^31 - x has
; to be learnt from that first lost check, from the step its empty ranking failed to rank.
(declare-sort Loc 0)
(declare-const l_init Loc)
(declare-const l_start Loc)
(declare-const l_loop Loc)
(assert (distinct l_init l_start l_loop))

(define-fun cfg_init ( (pc Loc) (src Loc) (rel Bool) ) Bool
  (and (= pc src) rel))

(define-fun cfg_trans2 ( (pc Loc) (src Loc)
                         (pc1 Loc) (dst Loc)
                         (rel Bool) ) Bool
  (and (= pc src) (= pc1 dst) rel))

(define-fun init_main ( (pc Loc) (x Int) ) Bool
  (cfg_init pc l_init true))

(define-fun next_main (
                 (pc Loc) (x Int)
                 (pc1 Loc) (xP Int)
             ) Bool
  (or
    (cfg_trans2 pc l_init pc1 l_start true)
    (cfg_trans2 pc l_start pc1 l_loop (>= xP 0))
    (cfg_trans2 pc l_loop pc1 l_loop (and (< x 2147483648) (= xP (+ x 1))))
  )
)
