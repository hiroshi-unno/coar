; Converted from TB/prob/markov_sym_AE.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 1 (both branches of the condition reduce to x = y, so choosing y = x wins with probability 1).
; Threshold 0.99, below the exact value, so the answer is sat.
(set-info :threshold 0.99)
(assert
    (forall ((x Real))
        (exists ((y Real))
            (random ((z (Uniform 0 1)))
                (or
                    (and
                        (<= z 0.5)
                        (= (+ x (* x y)) (+ (+ (/ x 3) (/ (* 2 y) 3)) (* x y)))
                    )
                    (and
                        (> z 0.5)
                        (= (+ (+ x y) (/ (* (* 2 x) y) 3)) (+ (* 2 y) (/ (* (* 2 x) y) 3)))
                    )
                )
            )
        )
    )
)