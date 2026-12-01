# Bounds whose certificates are not polynomial

Examples of the lower-bound literature collected because their values, and so the certificates a bound checker must
find, are in general not polynomial in the program state (exponential in a counter, `2^-floor(x)`, `(3/4)^N`, rational
functions); this was not checked file by file, and a few upper bounds have polynomial certificates. `_lb` asks a lower bound, `_ub` an upper bound, `_approx`
a bound below the value, `_comp` the complement of the source's quantity.

| prefix | source |
| --- | --- |
| `chatterjee22_fig2` | Chatterjee, Goharshady, Meggendorfer and Žikelić, CAV 2022, Fig. 2, https://doi.org/10.1007/978-3-031-13185-1_4 |
| `feng23_ex<N>` | Feng, Chen, Su, Kaminski, Katoen and Zhan, *Lower Bounds for Possibly Divergent Probabilistic Programs*, OOPSLA 2023, Example N, https://doi.org/10.1145/3586051 |
| `hark19_ex<N>` | Hark, Kaminski, Giesl and Katoen, *Aiming Low Is Harder: Induction for Lower Bounds in Probabilistic Program Verification*, POPL 2020, Example N, https://doi.org/10.1145/3371105 |
| `olmedo18_ex4-4`, `olmedo18_cwp2` | Olmedo, Gretz, Jansen, Kaminski, Katoen and McIver, *Conditioning in Probabilistic Programming*, TOPLAS 2018, Example 4.4, https://doi.org/10.1145/3156018 |

Other encodings of the same programs: `feng23_ex28_N4_ub_paper_lower_bound_as_upper_invalid` asks Feng et al.'s lower bound `1 - 10^-11` of Example 28 as an upper bound and is false (the value is
`10^12/(10^12 + 1)`, which `from_pgcl/feng23_ex28_N4_ub` asks); and `olmedo18_cwp2_{lb,ub}` state Example 4.4's `cwp2` as a
greatest fixpoint.

The QFL problems of the programs of `benchmarks/pGCL/bounds/non_polynomial_certificates/` listed in
`script/fetch/qfl-non-polynomial-certificates.queries` are not kept here: `script/fetch_benchmarks.sh
qfl-non-polynomial-certificates` prints them into `from_pgcl/`, one file per program under its stem
(`chatterjee22_fig2_lb`, `feng23_ex{16,26_a2b1,28_N4}_{lb,ub}`, `feng23_ex27_lb`, `feng23_ex24_lb_approx`, `feng23_ex29_lb_approx`,
`hark19_ex{43,51,52}_{lb,ub}`, `hark19_ex50_lb`), and compares them with `script/fetch/qfl-non-polynomial-certificates.pinned`. The files kept here
are those no listed program prints (the header of the `.queries` file says why for each) and the encodings above.
