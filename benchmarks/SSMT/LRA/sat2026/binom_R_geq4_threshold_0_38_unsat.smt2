; Converted from TB/prob/binom_R_geq4.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 3/8 (with s = y_1 + y_2 in [0,3], Pr(y_3 >= 4 - s) = s/4, and E[s]/4 = (1/2 + 1)/4 = 3/8).
; Threshold 0.38, above the exact value, so the answer is unsat.
(set-info :threshold 0.38)
(assert
    (random ((y_1 (Uniform 0 1)))
        (random ((y_2 (Uniform 0 2)))
            (random ((y_3 (Uniform 0 4)))
                (>= (+ (+ y_1 y_2) y_3) 4)
            )
        )
    )
)