# Bounds on programs that sample uniformly from [0, 1]

Every file here writes `unif r. F`, the integral of `F` over a value `r` drawn uniformly from [0, 1], so a solver
needs the integral binder to read it. The programs are the figures of Chatterjee, Goharshady, Meggendorfer and
Žikelić, *Sound and Complete Certificates for Quantitative Termination Analysis of Probabilistic Programs*, CAV 2022,
https://doi.org/10.1007/978-3-031-13185-1_4 (`chatterjee22_fig<N>_lb`: a lower bound the paper reports), and Example 25
(continuous sampling) of Feng, Chen, Su, Kaminski, Katoen and Zhan, *Lower Bounds for Possibly Divergent Probabilistic
Programs*, OOPSLA 2023, https://doi.org/10.1145/3586051 (`feng23_ex25_{lb,ub}`). The value `b` of Example 25 goes
negative on reachable states, which a QFL value cannot (values lie in [0, inf]). This is not a transcription error:
Example 25 has exactly the same guard, continuous draws, updates and postexpectation, and states the lower bound
`[n < 0] b + [n >= 0] (b + n/2)`. Its Section 3.2 footnote 3 nevertheless requires an arithmetic expression used as
an expectation to be non-negative on every reachable state. For example, from `(n, b) = (1, 0)`, a right step followed
by two left steps terminates at `n = 0` with `b = -r0 + r1 + r2`, which is negative on a set of positive measure.
The files are therefore retained source-derived inputs outside CoAR's QFL semantics, useful for parser and diagnostic
coverage but not for judging a QFL verdict. The paper proves only the lower bound `>= 0.5`; the tracked `*_ub` query
`<= 0.5` is a repository-derived tightness conjecture, not a claim of the paper. The source declares `n` integer;
the QFL file declares it real, but its query starts at 1 and every transition changes it by an integer, so every state
reachable from that query still has an integer `n`. Source checked against arXiv:2302.06082v1 on 2026-11-27.

`chatterjee22_fig10_lb` tests `x >= 100` on the value before the step where the paper's Fig. 10 tests the value after
it, so a run reaching 100 takes one more step before it is trapped; its value is at least the figure's, and the bound
0.88 holds for both. The program as the figure has it is `benchmarks/pGCL/bounds/uniform_sampling/chatterjee22_fig10_lb.pgcl`.

The QFL problems of `chatterjee22_fig{9,11,13,15,16,17,19}_lb` and `feng23_ex25_lb` are not kept here:
`script/fetch_benchmarks.sh qfl-uniform-sampling` prints them from the programs of
`benchmarks/pGCL/bounds/uniform_sampling/` listed in `script/fetch/qfl-uniform-sampling.queries` into `from_pgcl/` and
compares them with `script/fetch/qfl-uniform-sampling.pinned`. The other files here are hand-written (the header of
the `.queries` file says why each is not generated).
