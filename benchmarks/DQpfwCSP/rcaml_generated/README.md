# RCaml-generated dependency-quantified instances (a tracked cache)

This directory holds the instances whose class is DQpfwCSP (the interface premise skolemised into an `FN` witness), and `manifest.tsv`, the generator's record of every instance of both directories; the sibling directory is `benchmarks/DQpCSP/rcaml_generated`.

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
Later on 2026-11-10 the two `ghost_free_bfs_simpl_*` programs, whose instances RCaml's shadowing fix had changed, were
relabelled with `--run-secs 600` (a local build of 9cc2066af0): the unsafe one's violating run `test 0` is found only
with more than 60 s, and its `ui` and `fu` instances are labelled `unsat`.
are dumped with sort-polymorphic definitions checked once (`script/fetch/rcaml-dq.sortpoly`). Later that day two more programs of
`safety/pred_poly/`, `queue_handoff_two_contexts_{valid,invalid}` (written as the source of the hand-written
`arm_queue_dq_handoff_*` pair), were added the same way, universal-interface encoding only, by a build of 9cc2066af0
(main.exe md5 3ae9bbe7cfd1) with the generator of that commit (`--solve-secs 90`, default `--run-secs`).
On 2026-11-11 seven instances were added unlabelled (`--no-label --run-secs 30`, universal-interface encoding, a
build of 5dedba3eed with the handler-reading repair 58584f5cea): `popl24_arm_yield_{SAT,UNSAT}`, which the generator
could not read before that repair (an operation argument written with a type constraint), and five `pred_poly`
programs written for the full-universal encoding whose universal-interface instances had not been generated
(`argument_assert_one_use_{valid,invalid}`, `interface_three_universals_{valid,invalid}`, `shared_argument_two_uses_invalid`).

On 2026-11-11 eighteen unlabelled instances were labelled `sat` by relabelling their programs in place (the
generator's `--out` directories merged by `script/rcaml_dq_cache.py merge`; every relabelled file is byte-identical to
the cached one, and no other label changed). Sixteen were labelled by the generator's SPEC rule (a model of the
specialised Horn system re-verified clause by clause, `he=ok`, `spec-free=0`), which postdates their first labelling
and needs Python's `z3` module: `popl24_arm_{modulus,queue_1,queue_2}_SAT`, `pred_poly_app_two_instances_sat`,
`pred_poly_ghost_free_{amb_2,deferred_2,expectation,io_read_1,io_read_2,io_read_3}_sat`, `pred_poly_rec_iterate_sat`,
`safety_alg_eff_simple_pass_cont__1`, `safety_tacas2015_{forall_leq,sigma_sum}` and
`temporal_shift0_reset0_send_ready_raise__{1,2}`, by a local build of CoAR commit 5dedba3eed (main.exe md5
7f29c9622b1d) with that commit's generator at `--run-secs 120 --solve-secs 120`. Two more were labelled by the program-verdict rule
once RCaml had 900 s, where 60 s had given no answer: `effects_state_match_effect_sat_fu` and `popl24_arm_state_SAT_fu`
(an EC2 build of the same commit, main.exe md5 39ffb73b11db, `--run-secs 900 --solve-secs 600`). The manifest's
`source` column now names every program by its path after the 2026-11-09 layout change (49 rows rewritten; each
moved program is byte-identical at its new path).

On 2026-11-12 `popl24_arm_round_robin_SAT` was labelled `sat` by relabelling its program in place (an EC2 build of
branch `dqfix-1111`, main.exe md5 `05e99508`, `--run-secs 120 --solve-secs 3000 --check-budget-secs 1800`, 1 run):
PCSat's solution had been checked within the checker's fixed 240 s, which left 118 of its 364 constraints unchecked;
the budget is now PCSat's `budget_s_check_solution`, and with 1800 s the check passed all 364 (unchecked 0, failed 0).

**Is the cache current?** `script/check_rcaml_dq_cache.sh` re-runs the dump alone (no labelling) with today's
`main.exe` and lists the instances that changed, disappeared or are new, and the programs that therefore need
relabelling (`--all` also dumps every program, to find one that newly generates an instance).

**How to regenerate.** `PROGRAMS=<file of program paths> script/gen_rcaml_dq.sh` relabels those programs in place
(their instances and manifest rows are replaced); `script/fetch_benchmarks.sh rcaml-dq` regenerates the whole cache
when both directories are removed (`git checkout` brings these READMEs back). Both need `main.exe` built; a whole regeneration takes about an hour on four
lanes (`JOBS=4`). Both also need Python's `z3` module (pip package `z3-solver`) for the SPEC rule and the small forms:
since 2026-11-11 the generator refuses to start without it (a `DEPENDENCY-MISSING` line naming the module, exit 2),
because a run without it had skipped the rule silently and its merge dropped existing SPEC labels
(`choose_all_sat_oppoly`, `amb_3_simpl_sat_oppoly`), and `rcaml_dq_cache.py merge` refuses to replace a labelled
instance by one that came back unlabelled because the rule could not run. The EC2 hosts' Python 3.7 takes it as
`python3 -m pip install --user --only-binary :all: --no-deps z3-solver==4.15.4.0` plus `importlib_resources` (the
backport the bindings import below Python 3.9), installed on all twelve hosts on 2026-11-11; the SPEC rule then gives
there what it gives locally (`choose_all_sat_oppoly`: `spec-model=verified:63` on both).
