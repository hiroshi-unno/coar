# Examples of Kura, arXiv:2301.09997 (expected cost and cost moments by a CPS transformation)

Satoshi Kura, *Higher-Order Weakest Precondition Transformers via a CPS Transformation*, arXiv:2301.09997,
https://doi.org/10.48550/arXiv.2301.09997 (v2 of 2025-07-01 is retitled *A Category-Theoretic Framework for Syntactic
Computation of Generic Weakest Preconditions*).  The examples are those of § 2.3 (expected cost analysis), § 2.4 (cost
moment analysis) and Appendix C (an example program for expected cost analysis and cost moment analysis) of v2; v1
(2023-01-24) has none of them.  Each file is the CPS-transformed program of the paper, read with
`[@@@mode "hfl_prop_as_expectation"]` (the answer type `Prop` is the non-negative reals, `let rec` the least fixed
point), with an upper bound asserted on its value.  The bounds are not the paper's: the paper states none.

| file | paper | question | expected answer |
| --- | --- | --- | --- |
| `sec2.3_random_walk.ml` | § 2.3 | expected cost of the walk from 42 that steps down with probability 2/3, asserted in [0, 126] | `valid`: the value is 42 / (2/3 - 1/3) = 126 |
| `sec2.4_random_walk_ord2.ml` | § 2.4 | first and second moments of the same cost, asserted in [0, 126] and [0, 10000] | `invalid`: the second moment is 126^2 + 42 (1 - 1/9) / (1/3)^3 = 16884 |
| `appC_walk_update.ml` | App. C | expected cost of the walk from 1 whose step function is updated at each step with a probability drawn uniformly from [0, 1], asserted in [0, 10] | `valid` by a Monte Carlo estimate (about 6.86); not proved |
| `appC_walk_update_ord2.ml` | App. C | its first and second moments, asserted in [0, 10] each | `invalid` by a Monte Carlo estimate (second moment about 141); not proved |

Run with `-c ./config/solver/muval_qhfl.json -p qhfl`.  These programs were in no paper's evaluation.
