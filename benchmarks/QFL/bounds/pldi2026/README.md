# Inputs of Kura, Unno and Tsukada, PLDI 2026 (lower-bound verification)

Satoshi Kura, Hiroshi Unno and Takeshi Tsukada, *Supermartingales for Unique Fixed Points: A Unified Approach to Lower
Bound Verification*, PACMPL 10 (PLDI), 2026, https://doi.org/10.1145/3808348; artifact
https://doi.org/10.5281/zenodo.19068567.  This directory holds the files its tables ran on and every other encoding
of the same programs.  `script/bench_runs.txt` (corpus `pldi26ae_lower`) runs the Table 2 rows with their
configurations.

The programs are also written in pGCL, in `benchmarks/pGCL/bounds/pldi2026/`: one `.pgcl` per program, named by the
stem of the files here without `_lb`/`_ub`, whose QFL (`-c ./config/solver/printer.json -p pgcl`) equals the `.qhes` here up
to the normalisation `script/prob_bounds_render.py` states (`script/check_prob_bounds_render.sh` compares them, and
`script/prob_bounds_render.pairs` lists which file each renders).

## The files the tables ran on

| table row | file(s) |
| --- | --- |
| Table 2(a), lower and upper bound | `ert_coin_flip_{lb,ub}`, `ert_random_walk_{lb,ub}`, `ert_random_walk_2nd_{lb,ub}`, `feng23_ex30_{lb,ub}`, `chatterjee22_fig{6,7,8,20,21,24}_{lb,ub}`, `hark19_ex7_{lb,ub}`, `hark19_ex49_{lb,ub}`, `olmedo18_intro_cwp{1,2}_{lb,ub}` |
| Table 2(b) `feng23_ex19` | `feng23_ex19_lb_approx` (bound 1.0); the artifact also runs the exact upper bound `feng23_ex19_ub` |
| Table 2(b) `chatterjee22_fig14` | `chatterjee22_fig14_lb_branch_on_sum_decreasing_moves_only`: not Fig. 14 itself but four of its eight moves (those that lower x + y + z) under a refined branching; its least fixed point is below Fig. 14's, so a valid lower bound on it is one on Fig. 14 |
| Table 2(b) `chatterjee22_fig18`, `fig22`, `fig23` | `chatterjee22_fig18_lb`, `chatterjee22_fig22_lb`, `chatterjee22_fig23_lb` |
| Table 2(b) `hark19_ex53` | `hark19_ex53_lb_approx` (bound 10000; the value is infinite) |
| Appendix G, Table 5 | `wang19_fig3_pos_{lb,ub}`, `wang19_fig3_neg_reward_always_paid_{lb,ub}` (both arms of the source's inner choice pay the reward and its weights are 0.9/0.1 where the source writes 0.99/0.01: value 250 where the source's demonic value is 247.5) |

## Variants, not reported

| file | what it is |
| --- | --- |
| `chatterjee22_fig14_lb` | Fig. 14 of Chatterjee et al. (CAV 2022) itself, all eight moves; value about 0.0022 at (1, 1, 1) |
| `chatterjee22_fig14_lb_branch_on_sum` | Fig. 14's eight moves under the refined branching (x + y + z <= 3, >= 1, >= 0) |
| `chatterjee22_fig14_lb_orig` | Fig. 14 with one function per sampled coordinate |
| `chatterjee22_fig14_lb_simpl` | the walk on the sum x + y + z alone, from 3 |
| `chatterjee22_fig18_lb_orig`, `chatterjee22_fig23_lb_orig`, `chatterjee22_fig24_lb_orig` | earlier encodings: the divergence as a function `Y =mu Y`, Fig. 23's inner loop as a second function, Fig. 24's guards as one conjunction |
| `chatterjee22_fig23_lb_hints` | Fig. 23 with a template branch at x <= 1 that drops a move worth 0 there |
| `feng23_ex19_lb` | the exact lower bound 2 (the paper reports that it timed out) |
| `hark19_ex7_lb_orig`, `hark19_ex7_ub_orig`, `hark19_ex53_lb_orig_approx` | the Hark et al. loops with their flag `a` kept as an argument |
| `wang19_fig3_neg_demonic_lb`, `wang19_fig3_neg_demonic_ub`, `wang19_fig3_neg_demonic_int_lb` | Wang et al.'s Fig. 3 reward part with its own weights and nondeterministic choice (min 247.5, max 250); `_int` over an integer counter |
| `wp_random_walk_lb_approx`, `wp_random_walk_ub_approx` | Example 2.14's walk (termination probability), which the paper says is in its benchmark set but reports in no table |
