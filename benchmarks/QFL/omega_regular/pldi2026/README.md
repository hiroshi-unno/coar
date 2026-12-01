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
locations: the start, positive even, positive odd, negative); the other eight are as that commit has them.

## Variant, not in the paper

| file | what it is |
| --- | --- |
| `null_recurrence`, `null_recurrence_given_inv` | a null-recurrent variant of Ex. 3.8 (from `l0` enter `l1` with `x = 1`; double `x` with probability 1/2 or count it down at priority 3 back to `l0`), in no table; shipped with the paper's artifact.  The property holds almost surely (each excursion from `l0` is finite almost surely, so `l0`'s priority 2 recurs), but the expected excursion length is infinite: expected answer `valid`.  `null_recurrence` asks from `l0` with `x = 0`, `null_recurrence_given_inv` from every `x >= 0` |

The other directories of `QFL/omega_regular/` hold what the paper did not run: `cav2024/` (the source benchmarks of
Abate, Giacobbe and Roy that need parameter synthesis), `takisaka/` and `simple/`.
