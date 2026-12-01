# Random walks with omega-regular specifications, as bound queries

The nine Markov chains of the case studies of

> A. Abate, M. Giacobbe, D. Roy. *Quantitative Supermartingale Certificates*. CAV 2025.
> arXiv:2504.05065, Appendix I (equations 157-174), Tables 1 and 2.
> Artifact: doi:10.5281/zenodo.15315525.

re-encoded from the paper's equations as `.pgcl` programs (`-p pgcl`, in this directory). Their `.qhes` fixed-point
equation systems (`-p qfl`) are not kept: `script/fetch_benchmarks.sh qfl-omega-regular-walks` writes them, with the
same file stems, into `benchmarks/QFL/bounds/omega_regular_walks/` as CoAR's pGCL frontend reduces each program
(`main.exe -c ./config/solver/printer.json -p pgcl`). The artifact holds Python scripts that state the authors'
certificate constraints, not benchmark files; no file of it is copied here.

Each specification (GF, until, or a GF-to-GF implication) is reduced to the probability of reaching a set of states,
and each file's header states the reduction, the exact satisfaction probability with its derivation from the
characteristic equation of the walk, and the query. The control benchmarks of Table 2 have a parameter kappa that
the paper synthesises without printing its value; here it is fixed to the value in the model the artifact's own
script computes when run, and the header names the script and the value. Each chain is asked at its exact value, at 99/100 and 101/100 of it,
and at every bound the paper prints. The expected verdict in each file name is decided by the exact value only.

The artifact is distributed under the MIT licence:

```
MIT License

Copyright (c) 2024 Diptarko Sur Roy

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
