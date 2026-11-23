; Converted from TB/base/ex2.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 0 (any x < 1/2 falsifies x >= 1/2, so the infimum over x is 0).
; Threshold 0.01, above the exact value, so the answer is unsat.
(set-info :threshold 0.01)
(assert
    (forall ((x Real))
        (random ((y (Uniform 0 1)))
            (=>
                (and
                    (<= 0 x)
                    (<= x 1)
                )
                (and
                    (>= x 0.5)
                    (>= y 0.5)
                )
            )
        )
    )
)