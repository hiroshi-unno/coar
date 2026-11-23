; Converted from TB/prob/binom_R_geq2.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 1/6 (Pr(U1+U2+U3 >= 2) = Pr(U1+U2+U3 <= 1) = 1/6 by the symmetry u -> 1-u).
; Threshold 0.17, above the exact value, so the answer is unsat.
(set-info :threshold 0.17)
(assert
    (random ((y_1 (Uniform 0 1)))
        (random ((y_2 (Uniform 0 1)))
            (random ((y_3 (Uniform 0 1)))
                (>= (+ (+ y_1 y_2) y_3) 2)
            )
        )
    )
)