# Assertion-violation probabilities of small probabilistic loops, as bound queries

The four programs printed as listings in

> A. Abate, A. Edwards, M. Giacobbe, H. Punchihewa, D. Roy. *Quantitative Verification with Neural Networks*.
> Logical Methods in Computer Science 22(2:4), 2026. doi:10.46298/lmcs-22(2:4)2026.
> Listings 1-4 (p. 4:21), Table 1 (p. 4:17).

written by hand from the listings as integer pGCL programs (`-p pgcl`), one file per query. The article is licensed
under the Creative Commons Attribution License 4.0 (https://creativecommons.org/licenses/by/4.0/); the article, its
arXiv version (arXiv:2301.06136) and its CONCUR 2023 version link no artifact, so the listings are the only source.

The translation is the same in every file: a loop `while G do assert (A); body od` becomes `while (G & A) { body }`,
and the probability that the assertion fails is the expectation of `[G & not A]` when that loop exits; a sample
`p ~ Bernoulli(r)` followed by `if p == 1 then S else T` becomes the probabilistic choice `{S}[r]{T}`.

Each file's header gives the listing, the equation for the probability that its assertion fails, the exact value of
that probability (exact rational arithmetic), and the query. Each program is asked at its exact value as an upper and
as a lower bound, at 99/100 of it as an upper bound, at 101/100 of it as a lower bound, and at every upper bound
Table 1 prints for it (the Farkas' Lemma column and both neural columns). The expected verdict in each file name is
decided by the exact value only.

| stem prefix | listing | value |
| --- | --- | --- |
| `walk_down_two_up_one_exceed_100_from_10` | Listing 2, repulse100 | about 9.56e-20 |
| `faulty_counter_to_10_fault_1_in_1000` | Listing 1, faulty loop | 1 - (999/1001)^10, about 0.019801 |
| `faulty_counter_from_1_to_10_fault_1_in_1000_then_1_in_100` | Listing 4, faulty concave | 1 - (999/1001)^3 (99/101)^6, about 0.11839 |
| `drift_walk_y_past_10_within_51_steps` | Listing 3, cliff crossing | about 8.60e-10 |

The three upper bounds Table 1 prints for faulty loop (0.0181, 0.0195, 0.0184) are below the value of the program
as listed, so those three files are labelled invalid.

The QFL problems of these programs (`benchmarks/QFL/bounds/assertion_violation_walks/`, `-p qfl`) are generated, not
tracked: `script/fetch_benchmarks.sh qfl-assertion-violation-walks` writes each program's QFL as CoAR's pGCL frontend
reduces it (`script/gen_qhes_from_pgcl.sh`).
