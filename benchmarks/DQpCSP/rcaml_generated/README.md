# RCaml-generated dependency-quantified instances (a tracked cache)

This directory holds the RCaml-generated dependency-quantified instances whose class is DQpCSP (no witness
obligation). The sibling directory `benchmarks/DQpfwCSP/rcaml_generated` holds those whose class is DQpfwCSP, and
its `README.md` and `manifest.tsv` cover both directories: which programs the instances come from, the encodings and
their name suffixes, what each label (`sat`, `unsat`, `unlabelled`) rests on, the labels that need more than the
default limits, and how to check and regenerate the cache. Every instance of this directory has its row, with the
evidence for its label, in `benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv`.

One label of this directory was set by hand and is not reproduced by a regeneration:
`functors_two_step_runs_invariant_sat_flowdeps_sat`, `sat` because its full-signature twin
`functors_two_step_runs_invariant_sat_sat` is (for a functor body whose constraints are Horn, the restricted
dependency sets an `_flowdeps` instance carries do not change satisfiability).
