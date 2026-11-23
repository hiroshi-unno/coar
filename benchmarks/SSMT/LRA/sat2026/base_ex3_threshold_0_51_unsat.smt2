; Converted from TB/base/ex3.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 1/2 (forall z in [0,1] forces x = 0 (when y >= 1/2) or x = 1 (when y < 1/2); either choice wins with probability 1/2, any other x with 0).
; Threshold 0.51, above the exact value, so the answer is unsat.
(set-info :threshold 0.51)
(assert
    (exists ((x Real))
        (random ((y (Uniform 0 1)))
            (forall ((z Real))
                (and
                    (and
                        (<= 0 x)
                        (<= x 1)
                    )
                    (=>
                        (and
                            (<= 0 z)
                            (<= z 1)
                        )
                        (or
                            (and
                                (>= y 0.5)
                                (>= z x)
                            )
                            (and
                                (< y 0.5)
                                (<= z x)
                            )
                        )
                    )
                )
            )
        )
    )
)