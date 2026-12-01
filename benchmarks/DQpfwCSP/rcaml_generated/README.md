# RCaml-generated dependency-quantified instances (a tracked cache)

This directory holds the instances whose class is DQpfwCSP (the interface premise skolemised into an `FN` witness),
and `manifest.tsv`, the generator's record of every instance of both directories; the sibling directory
`benchmarks/DQpCSP/rcaml_generated` holds those whose class is DQpCSP (no witness obligation).

**What they are.** For each OCaml program of `benchmarks/OCaml`, `benchmarks/HFL/ocaml` and `benchmarks/QHFL`
(outside `obsolete/` and `unused/`, less the programs of `script/fetch/rcaml-dq.exclude`) in which RCaml checks a
predicate-polymorphic definition once, for every behaviour of its functional parameters, rather than copying it per
use, the problem RCaml prints, in the dependency-quantified syntax (`set-logic DQHORN`, `declare-forall-fun`,
`declare-dep-exists-fun`). The encoding is sound: a solution of the instance types the program, so a satisfiable
instance means a safe program. It is not known to be complete, so a safe program's instance may be unsatisfiable.

**Encodings.** Every program is generated under the universal-interface encoding of predicate polymorphism (instance
names with no encoding suffix). Some are also generated under another encoding, with a suffix before the label:
`_fu`, the full-universal encoding (a first-order argument's refinement is a universal each use instantiates; the
programs of `script/fetch/rcaml-dq.fu`); `_flowdeps`, a functor body's unknowns given only the parameter members each
can need (`script/fetch/rcaml-dq.flowdeps`); `_oppoly`, per-operation predicate polymorphism for effect handlers
(`script/fetch/rcaml-dq.oppoly`); `_oppolyrv`, the same with the resumed value's type in the operation universal's
scope (`script/fetch/rcaml-dq.oppolyrv`). The other lists of `script/fetch/rcaml-dq.*` name programs dumped with one
more RCaml option set (for example `rcaml-dq.sortpoly`, sort-polymorphic definitions checked once).

**Names.** An instance is named `<program path, non-alphanumerics as _>[_<encoding>]_<label>.smt2`, with `__<k>` for
the k-th instance of a program with several; the manifest's `source` column gives each instance's program by its
path in this tree.

**Labels.** The label is `sat`, `unsat` or `unlabelled` and rests on evidence about the instance, never on the
program's name; the manifest's `evidence` column gives each instance's.
- `unsat`: a run of the program that violates the assertion, found by RCaml's evaluator and replayed in native OCaml
  (`script/rcaml_replay.py`), so the program is unsafe and, by the encoding's soundness, the instance unsatisfiable;
  or, for a functor (whose body RCaml's evaluator cannot run), a bundle of concrete modules satisfying the parameters'
  contracts under which the program fails natively (`script/functor_witnesses/`); or a refutation of SPEC (each
  dependent unknown specialised at the instances it is used with, a first-order Horn system) whose ground derivation
  of false is re-verified step by step.
- `sat`: a PCSat solution of the instance re-verified clause by clause; or the program-verdict rule (RCaml proves the
  program safe with re-verified solutions, and every definition checked once is non-recursive, emits only clauses
  headed by its renamed predicates, and is used once); or a model of SPEC re-verified clause by clause.
- `unlabelled`: none of the above; the manifest says why. A solver's own `unsat` is recorded there and is not a label.

One label was set by hand and is not reproduced by a regeneration:
`functors_two_step_runs_invariant_sat_flowdeps_sat`, `sat` because its full-signature twin
`functors_two_step_runs_invariant_sat_sat` is (for a functor body whose constraints are Horn, the restricted
dependency sets an `_flowdeps` instance carries do not change satisfiability).

**Labels that need more than the default limits** (`RUN_SECS=60`, `SOLVE_SECS=90`); a regeneration at the defaults
may leave these unlabelled:

| instances | how their label was obtained |
| --- | --- |
| `popl24_arm_bfs_UNSAT_unsat` | `RUN_SECS=180` (the violating run is found only with more time) |
| `pred_poly_ghost_free_bfs_simpl_unsat{,_fu}_unsat` | `RUN_SECS=600` (the violating run `test 0`) |
| `effects_state_match_effect_sat_fu_sat`, `popl24_arm_state_SAT_fu_sat` | `RUN_SECS=900 SOLVE_SECS=600` (program-verdict rule) |
| `popl24_arm_round_robin_SAT_sat` | `script/gen_rcaml_dq_corpus.py --run-secs 120 --solve-secs 3000 --check-budget-secs 1800`: PCSat's solution has 364 constraints, which the solution checker's default budget does not cover |
| `*_oppolyrv_sat` | `SPEC_SECS=1800`, with `DQSMALL_SPEC_CLI` naming a Z3 5.1.0 executable (the SPEC rule) |

**Why they are tracked.** The instances are generated, but their labels cost an RCaml run and a PCSat run per program
and PCSat's answers move between runs, so the labelled set is kept as a cache of that generation rather than
regenerated at fetch time.

**Is the cache current?** `script/check_rcaml_dq_cache.sh` re-runs the dump alone (no labelling) with today's
`main.exe` and lists the instances that changed, disappeared or are new, and the programs that therefore need
relabelling (`--all` also dumps every program, to find one that newly generates an instance).
`script/check_rcaml_dq_readback.sh` checks that every file reads back.

**How to regenerate.** From the repository root, with `main.exe` built:

```bash
PROGRAMS=<file of program paths> script/gen_rcaml_dq.sh   # relabel those programs in place (files and manifest rows replaced)
script/fetch_benchmarks.sh rcaml-dq                        # the whole cache, once both directories' instances and manifest are removed
```

The README files are tracked, so `git checkout` brings them back after a removal. A whole regeneration takes about
an hour on four lanes (`JOBS=4`). Both need the `ocaml` toplevel on `PATH` (the replay of violating runs) and Python's
`z3` module (pip package `z3-solver`; under Python < 3.9 also `importlib_resources`) for the SPEC rule: without the
module the generator refuses to start (a `DEPENDENCY-MISSING` line naming it, exit 2), and `script/rcaml_dq_cache.py
merge` refuses to replace a labelled instance by one that came back unlabelled because a rule could not run.
