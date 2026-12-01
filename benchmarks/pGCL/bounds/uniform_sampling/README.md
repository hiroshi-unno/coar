# Bounds on programs that sample uniformly from an interval: the programs

The programs of `benchmarks/QFL/bounds/uniform_sampling/` written by hand as pGCL (`-p pgcl`) from their source
papers, one file per query; `x := unif_c(a, b)` draws `x` uniformly from [a, b]. Each file's header gives the source,
the program, the translation, the value and the expected verdict; the stems are those of the QFL files they render.

| file | source |
| --- | --- |
| `chatterjee22_fig1_lb` | Chatterjee, Goharshady, Meggendorfer and Žikelić, *Sound and Complete Certificates for Quantitative Termination Analysis of Probabilistic Programs*, CAV 2022, Fig. 1, https://doi.org/10.1007/978-3-031-13185-1_4 |
| `chatterjee22_fig<N>_lb`, N = 5, 9-13, 15-17, 19 | the same paper, Fig. N of Appendix J of its extended version, https://hal.science/hal-03675086v1 (PDF pp. 36-39); the bound is the one its Table 2 reports |
| `feng23_ex25_lb` | Feng, Chen, Su, Kaminski, Katoen and Zhan, *Lower Bounds for Possibly Divergent Probabilistic Programs*, OOPSLA 2023, Example 25, https://doi.org/10.1145/3586051 |

Each figure program is the figure's, with its invariant annotations left out. Where a QFL file of the same stem and
the figure differ, the program follows the figure: the QFL file `chatterjee22_fig10_lb` tests `x >= 100` on the value
before the step, the figure on the value after it, so the QFL file lets a run take one more step once it has reached
100 (its value is at least the figure's). A nondeterministic initial value (`x := ndet(I)`, Figs. 15 and 16) is the
uninitialised variable, asked for every value, restricted to `I` by an outer `if` whose `else` branch (`skip`, value 1)
meets the bound.

Not written as pGCL here: `feng23_ex25_ub` (the choice weight `p` is a program variable inside a loop: the frontend
refuses an upper bound there).
