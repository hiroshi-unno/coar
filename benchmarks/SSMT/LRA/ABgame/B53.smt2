; Converted from TB/game/B53.json of the SSMT tool of Lin, Su, Jiang and Unno (SAT 2026),
; github.com/NTU-ALComLab/SSMT at commit 2bf82ac, by script/ssmt_json_to_smt2.py (nested encoding:
; an existential variable's domain is conjoined and a universal variable's domain guards the rest).
; Exact probability of the formula: 1/5 (the event is z >= 0.3 - 8x + 2y, whose probability (9x - y + 0.2)/(2x + 2y + 1) decreases in y and increases in x, so the value is the one at x = y = 0: 0.2/1).
(assert
    (forall ((x Real))
        (exists ((y Real))
            (random ((z (Uniform (- (+ (+ x y) 0.5)) (+ (+ x y) 0.5))))
                (=>
                    (and
                        (<= 0 x)
                        (<= x 0.5)
                    )
                    (and
                        (and
                            (<= 0 y)
                            (<= y 0.5)
                        )
                        (>= (+ (+ (- (* 80 x) (* 20 y)) (* 10 z)) 50) 53)
                    )
                )
            )
        )
    )
)