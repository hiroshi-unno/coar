; Example 8 of Lin, Su, Jiang and Unno, "Exact Symbolic Reasoning for Nonlinear Stochastic SMT via
; Cylindrical Algebraic Decomposition" (SAT 2026): exists x in [0, oo). forall y in [0, 10].
; z ~ U(0, 20). ite(y >= x, x + y >= z, x <= z), in the nested encoding (the existential domain
; conjoined, the universal domain guarding the rest). Exact probability 2/3 (their Examples 9-11:
; min(x/10, 1 - x/20) on (0, 10], maximised at x = 20/3), which does not exceed the threshold 67/100.
(set-info :threshold 67/100)
(assert
  (exists ((x Real))
    (forall ((y Real))
      (random ((z (Uniform 0 20)))
        (and (<= 0 x)
             (=> (and (<= 0 y) (<= y 10))
                 (ite (>= y x) (>= (+ x y) z) (<= x z))))))))
