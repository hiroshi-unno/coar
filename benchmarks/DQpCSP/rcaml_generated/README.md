# RCaml-generated dependency-quantified instances (a tracked cache)

This directory holds the instances whose class is DQpCSP (no witness obligation); their manifest rows are in `benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv`; the sibling directory is `benchmarks/DQpfwCSP/rcaml_generated`.

**What they are.** For each OCaml program of `benchmarks/OCaml`, `benchmarks/HFL/ocaml` and `benchmarks/QHFL`
(outside `obsolete/` and `unused/`) in which RCaml's universal-interface encoding of predicate polymorphism checks a
definition once, the problem that encoding prints, in the dependency-quantified syntax (`declare-forall-fun`,
`declare-dep-exists-fun`). An instance is named `<program path, non-alphanumerics as _>_<label>.smt2`, with
`__<k>` for the k-th instance of a program with several. The label is `sat`, `unsat` or `unlabelled` and rests
on evidence about the instance, never on the program's name: `unsat` from a violating run of the program that
replays in native OCaml or, for a functor (whose body RCaml's evaluator cannot run), from a bundle of concrete modules
satisfying the parameters' contracts under which the program fails natively (`script/functor_witnesses/`), `sat` from a PCSat solution re-verified clause by clause or from the program-verdict rule
(the program is proved safe with re-verified solutions and every definition checked once is non-recursive, emits only
clauses headed by its renamed predicates, and is used once); the manifest gives each instance's evidence. One label
was set by hand and is not reproduced by a regeneration: `functors_two_step_runs_invariant_sat_flowdeps_sat`, `sat`
because its full-signature twin `functors_two_step_runs_invariant_sat_sat` is (for a functor body whose constraints are
Horn, the restricted dependency sets an `_flowdeps` instance carries do not change satisfiability).

**Why they are tracked.** The instances are generated, but their labels cost an RCaml run and a PCSat run per program
and PCSat's answers move between runs, so the labelled set is kept as a cache of that generation rather than
regenerated at fetch time.

**How they were made.** `script/gen_rcaml_dq_corpus.py` on 2026-11-09: the dump (`--no-label --run-secs 30`) by a
build of CoAR commit 9ce0c334e1, the labels (`--run-secs 60 --solve-secs 90`, with `--out benchmarks --manifest
benchmarks/DQpfwCSP/rcaml_generated/manifest.tsv`) by a build of 7d5ed7a9d6 with the generator of 3dc014fee0; one
program (`popl24/arm/bfs-UNSAT`) was relabelled with `--run-secs 180`, and six `safety/tacas2015` instances were
relabelled by the PCSat solution check of 8f4543dc79, their files unchanged. Three programs,
`safety/tacas2015/{fun_list,map_filter,forall_eq_pair}`, generated instances that did not read back and were left out;
the printer has since been repaired, they read back, and they are not in this cache until it is regenerated
(`script/fetch/rcaml-dq.exclude` lists the programs never given to the generator, each with its reason).
On 2026-11-10 fourteen programs of `benchmarks/OCaml/safety/pred_poly/` were added in place (`ghost_free_*` copies of
POPL 2024 ARM programs, generated as the counterparts of the hand-written instances of `benchmarks/DQpCSP/arm`) by a
build of 910c002d08 with the generator of 82bb58a50b, under both encodings; the four `ghost_free_safe_div_*` among them
are dumped with sort-polymorphic definitions checked once (`script/fetch/rcaml-dq.sortpoly`).
On 2026-11-23 the `_oppolyrv` instances of `ghost_free_state_*` and `ghost_free_queue_1_*` were added in place
(`gen_rcaml_dq_corpus.py --encoding oppolyrv --spec-secs 1800` with `DQSMALL_SPEC_CLI` naming a Z3 5.1.0 executable,
by a build of `cea0836f57`; `queue_1` through `script/fetch/rcaml-dq.opscope`); their rows were added to
the manifest by hand, since `rcaml_dq_cache.py merge` replaces every encoding's rows of a listed program. The two
`_oppoly` instances of `ghost_free_queue_1_*` were regenerated the same day under `--encoding oppoly` with the same
build (the list sets its field under every encoding); their labels did not change.

**Is the cache current?** `script/check_rcaml_dq_cache.sh` re-runs the dump alone (no labelling) with today's
`main.exe` and lists the instances that changed, disappeared or are new, and the programs that therefore need
relabelling (`--all` also dumps every program, to find one that newly generates an instance).

**How to regenerate.** `PROGRAMS=<file of program paths> script/gen_rcaml_dq.sh` relabels those programs in place
(their instances and manifest rows are replaced); `script/fetch_benchmarks.sh rcaml-dq` regenerates the whole cache
when both directories are removed (`git checkout` brings these READMEs back). Both need `main.exe` built; a whole regeneration takes about an hour on four
lanes (`JOBS=4`).
