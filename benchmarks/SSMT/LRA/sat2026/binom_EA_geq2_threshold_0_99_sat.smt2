; Converted from TB/prob/binom_EA_geq2.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 1 (choose a = 2/3: every draw is at least a, so y_1 + y_2 + y_3 >= 3a = 2 for every b).
; Threshold 0.99, below the exact value, so the answer is sat.
(set-info :threshold 0.99)
(assert
    (exists ((a Real))
        (forall ((b Real))
            (random ((y_1 (Uniform a b)))
                (random ((y_2 (Uniform a b)))
                    (random ((y_3 (Uniform a b)))
                        (and
                            (and
                                (<= 0 a)
                                (< a 1)
                            )
                            (=>
                                (and
                                    (< a b)
                                    (<= b 1)
                                )
                                (>= (+ (+ y_1 y_2) y_3) 2)
                            )
                        )
                    )
                )
            )
        )
    )
)