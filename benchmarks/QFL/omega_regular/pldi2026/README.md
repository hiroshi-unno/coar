# Inputs of Kura and Unno, PLDI 2026 (omega-regular verification)

Satoshi Kura and Hiroshi Unno, *A Hierarchy of Supermartingales for omega-Regular Verification*, PACMPL 10 (PLDI),
2026, https://doi.org/10.1145/3808257; artifact https://doi.org/10.5281/zenodo.19068497.  Table 1 runs its nine
benchmarks "with manually provided invariants": the `*_given_inv.qhes` files here (corpus `pldi26ae_omega` of
`script/bench_runs.txt`).  Each has a variant without the invariant, `<name>.qhes`, which asks the source's question
from its initial state and leaves the invariant to the checker; those are not reported in the paper.

| Table 1 row | file it ran on | variant, not reported |
| --- | --- | --- |
| ex_3_8 | `ex3_8_given_inv` | `ex3_8` |
| ex_3_9 | `ex3_9_given_inv` | `ex3_9` |
| ex_3_9_rw | `ex3_9_rw_given_inv` | `ex3_9_rw` |
| ex_4_11 | `ex4_11_given_inv` | `ex4_11` |
| EvenOrNegative | `EvenOrNegative_given_inv` | `EvenOrNegative` |
| PersistRW | `PersistRW_given_inv` | `PersistRW` |
| RecurRW | `RecurRW_given_inv` | `RecurRW` |
| GuaranteeRW | `GuaranteeRW_given_inv` | `GuaranteeRW` |
| Temperature2 | `Temperature2_given_inv` | `Temperature2` |

`EvenOrNegative_given_inv` was corrected on 2026-03-24, six days after this repository's artifact commit (its four
locations: the start, positive even, positive odd, negative); the other eight are as that commit has them.  The other files of `QFL/omega_regular/` are benchmarks
the paper did not run (they need parameter synthesis, or are not in it).
