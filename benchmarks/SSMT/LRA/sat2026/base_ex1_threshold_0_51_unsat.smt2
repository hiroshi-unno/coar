; Converted from TB/base/ex1.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 1/2 (E_x[sup_{y in [x,1]} Pr_z(y <= z)] = E_x[1 - x] = 1/2).
; Threshold 0.51, above the exact value, so the answer is unsat.
(set-info :threshold 0.51)
(assert
    (random ((x (Uniform 0 1)))
        (exists ((y Real))
            (random ((z (Uniform 0 1)))
                (and
                    (and
                        (<= 0 y)
                        (<= y 1)
                    )
                    (and
                        (>= y x)
                        (<= y z)
                    )
                )
            )
        )
    )
)