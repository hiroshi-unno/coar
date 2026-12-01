# Bounds whose certificates are not polynomial: the programs

The programs of `benchmarks/QFL/bounds/non_polynomial_certificates/`, written by hand as pGCL (`-p pgcl`) from the
examples of the source papers, one file per query; each file's header gives the example, the program as the paper
prints it, the translation, the value and the expected verdict. The stems are those of the QFL files they render.

| prefix | source |
| --- | --- |
| `feng23_ex<N>` | Feng, Chen, Su, Kaminski, Katoen and Zhan, *Lower Bounds for Possibly Divergent Probabilistic Programs*, OOPSLA 2023, Example N, https://doi.org/10.1145/3586051 |
| `hark19_ex<N>` | Hark, Kaminski, Giesl and Katoen, *Aiming Low Is Harder: Induction for Lower Bounds in Probabilistic Program Verification*, POPL 2020, https://doi.org/10.1145/3371105, Example N of the extended version arXiv:1904.01117v3, https://doi.org/10.48550/arXiv.1904.01117 |
| `chatterjee22_fig2` | Chatterjee, Goharshady, Meggendorfer and Žikelić, *Sound and Complete Certificates for Quantitative Termination Analysis of Probabilistic Programs*, CAV 2022, Fig. 2, https://doi.org/10.1007/978-3-031-13185-1_4, read in the extended version https://hal.science/hal-03675086v1 (PDF p. 15) |
| `olmedo18_ex4-4` | Olmedo, Gretz, Jansen, Kaminski, Katoen and McIver, *Conditioning in Probabilistic Programming*, TOPLAS 2018, Example 4.4, https://doi.org/10.1145/3156018 |

Where an example states no initial state or bound, the header names the point and the bound the file asks. The
expected verdict is decided by the value: `hark19_ex52_ub` asks an upper bound below the value (9/4), and
`hark19_ex48_N2` asks the expected runtime of the whole program, `x := N` included (16), where the QFL files of the
same stem ask it from the loop (15).

`olmedo18_ex4-4_{lb,ub}` ask the example's conditional probability `cwp[c_tails]([m = 1]) = 1/4`; the QFL files
`olmedo18_ex4-4_cwp{1,2}_*` ask its two components (`1/8` and `1/2`) instead.

Not written as pGCL here: the upper-bound twins `feng23_ex27_ub` and `hark19_ex50_ub` (a choice weight over program
variables inside a loop: the frontend refuses an upper bound there, since a run reaching a weight outside [0, 1]
would be worth +oo).
