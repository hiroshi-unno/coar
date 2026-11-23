# RCaml-generated ghost-parameter instances whose ghost sites were all resolved (CHC)

The ghost-parameter instances (POPL 2013's extra parameters, `config/solver/rcaml_ghost_printer.json` with
`ghost_effects`) in which RCaml's elimination resolved every site, so that no functional unknown is left and the
problem is a set of constrained Horn clauses. How they are made, what their labels rest on and the manifest that lists
them are in `benchmarks/pfwnCSP/rcaml_ghost/README.md` and `benchmarks/pfwnCSP/rcaml_ghost/manifest.tsv`. They are a cache of that generation: `script/check_rcaml_dq_derived.sh --ghost-only` says whether
they are current, and `script/gen_rcaml_dq_derived.sh ghost` regenerates them.
