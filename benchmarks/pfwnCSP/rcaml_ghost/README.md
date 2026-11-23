# RCaml-generated ghost-parameter instances (POPL 2013's extra parameters)

**What they are.** For an OCaml program, the constraint problem RCaml prints with ghost parameters on
(`config/solver/rcaml_ghost_printer.json`, with `ghost_effects` and without PCSat's preprocessing): an integer
parameter is inserted before every function-typed parameter, and at every call that passes a function there, a
fresh site whose value the constraint solver chooses as a function of the integer variables in scope (an `FN`
unknown `ghost_inst<N>`, written `declare-fnp`). This is the translation of Unno, Terauchi and Kobayashi, POPL 2013,
with which refinement typing is relatively complete for their language; with `ghost_effects` an effectful program's
operations get a ghost argument too, the ghost that POPL 2024's benchmarks wrote by hand. The problems are pfwnCSP
(functional unknowns, no universal) or, where RCaml's elimination resolved every site (a site with one candidate),
CHC; the CHC ones are in `benchmarks/CHC/rcaml_ghost/`, and this directory's `manifest.tsv` lists both. They are named `<program path, non-alphanumerics as _>_ghost_<label>.smt2` (`__<k>` for
the k-th assertion of a program with several).

**Labels** (`manifest.tsv` here gives each one's evidence): `unsat` from a violating run of the program replayed in
native OCaml (the translation is sound, so a solution would type the program); `sat` only from PCSat's solution
re-verified clause by clause (the relative completeness of the ghost encoding is argued, not proved, so a program's
safety does not label its instance); otherwise `unlabelled`. A solver's own `unsat` is recorded and is not a label.

**Which programs.** The programs that need ghosts: those of the 2026-11-08 ghost-route corpus run whose RCaml
answer without ghosts was neither `valid` nor `invalid` (`safety/tacas2015`, `safety/simple`, `safety/ADTs` and
`HFL/ocaml`), the four POPL 2013 pins `safety/simple/ghost_*`, and the ghost-free copies of the POPL 2024 ARM
programs `safety/pred_poly/ghost_free_*` (without `ghost_free_amb_3_simpl_invalid`, on which RCaml's constraint
generation is unsound). How they were made (2026-11-10): `script/gen_rcaml_dq_corpus.py --encoding ghost --run-secs 60
--solve-secs 90`, the generator of CoAR commit be1e9d854a and a build of b2d23decbd (main.exe md5 5a141d6780ef), on
EC2, one run per program. 58 programs: 59 instances (21 pfwnCSP, 38 CHC), 13 `sat`, 14 `unsat`, 32 unlabelled (12, 14 and 33 since the relabelling of 2026-11-11 below; 12, 16 and 31 since 2026-11-12); 8
programs without an instance (6 dumps failed or timed out, and `ghost_free_shift_{valid,invalid}` got no ghost). Ghosts at the
functions that run a handler are not inserted (RCaml's `ghost_skip_handler_sites`, on by default), which is why
several safe ARM programs' instances are answered `unsat` by PCSat: a solver's `unsat` is not a label.

**A cache, not a hand-kept set.** The instances are tracked only because their labels cost an RCaml run and a PCSat
run per program, and PCSat's answers move between runs. The programs are listed in `script/fetch/rcaml-dq.ghost`.
**Is it current?** `script/check_rcaml_dq_derived.sh --ghost-only` re-dumps every listed program with today's
`main.exe` (`gen_rcaml_dq_corpus.py --encoding ghost --no-label`) and lists each instance that changed, disappeared or
is new, and the programs whose instances need relabelling; it ends with a `DONE` line. **How to regenerate.**
`script/gen_rcaml_dq_derived.sh ghost [LIST]` runs `gen_rcaml_dq_corpus.py --encoding ghost --run-secs 60 --solve-secs 90`
on the programs LIST names (default: all of `script/fetch/rcaml-dq.ghost`) and replaces their files and manifest rows
here and in `benchmarks/CHC/rcaml_ghost/`.

**Relabelled 2026-11-11** (branch `armgen-1110`, a local build of 9cc2066af0, `--run-secs 120 --solve-secs 90`, 1 run;
`bfs_simpl_unsat` with `--run-secs 600`). The 12 programs whose instances RCaml's shadowing fix of 2026-11-10 had
changed or removed (`ghost_free_amb_2_*`, `_amb_3_sat`, `_amb_3_simpl_sat`, `_bfs_simpl_unsat`, `_io_read_{1,2,3}_*`,
`_queue_2_sat`, `_state_*`) were regenerated. Labels stayed as before except `ghost_free_amb_3_simpl_valid`, which
loses its `sat` (PCSat timed out at 90 s on the changed instance; 1 run).

**Regenerated 2026-11-12** (branch `dqfix-1111`, an EC2 build of the branch, main.exe md5 `05e99508`, 1 run). The
printer had declared five instances' unknowns under names beginning with `@` (RCaml names them after list append),
which SMT-LIB reserves for solvers and the reader refuses, so `benchmarks/CHC/rcaml_ghost/pred_poly_ghost_free_{bfs_simpl_sat,queue_1_sat,queue_2_sat}_ghost_unlabelled`
and `..._{bfs_simpl_unsat,queue_1_unsat}_ghost_unsat` did not read back. The printer now writes such a name as
`coar!@...`; the five were regenerated (`--run-secs 60 --solve-secs 90`, `--run-secs 600` for `bfs_simpl_unsat`), each
equal to the old file up to that renaming (and, in `bfs_simpl_unsat`, one fresh constant's number), labels unchanged.
`script/check_rcaml_dq_readback.sh` now reads every file of the generated caches. The same day the replay learned to
follow a run's recorded nondeterministic choices (`external nondet_bool : unit -> bool = "unknown"`), and the two
programs whose violating run draws from such an external were relabelled (`--run-secs 120 --solve-secs 90`):
`safety_simple_ghost_app_swapped_args_unsat_ghost` and `safety_simple_ghost_succ_closures_unsat_ghost`, `unlabelled`
to `unsat` (run `main 0`, an assertion failed, replayed natively).

**Regenerated 2026-11-12** (branch `benchtidy-1111`, a build of its merge with develop `35cf5c7ab4`, with the fix below, `--run-secs 600
--solve-secs 90`, 1 run): `ghost_free_bfs_simpl_valid` and `ghost_free_bfs_simpl_invalid`. Decoding a Z3 model drew fresh
names in a number that varied between runs, so these two printed differently from run to run; with the fix the
dump is the same on every run, and the two instances were written again (labels unchanged).

**Added 2026-11-20** (branch `rcamlexn3-1120`, an EC2 build of `2c73631491`, `script/gen_rcaml_dq_derived.sh ghost` on
the two programs, `--run-secs 60 --solve-secs 90`, Python z3 4.12.2, 1 run): `tacas2015/fold_div.ml` and
`fold_div-e.ml`, listed here before without an instance, now print one: RCaml reads their OCaml exception and the
assertion of an operation-free type on a `main` that may raise it under a handler that fails on every exception.
`safety_tacas2015_fold_div_ghost_sat.smt2` is `sat` (PCSat's solution re-verified, 43 clauses passed);
`safety_tacas2015_fold_div_e_ghost_unlabelled.smt2` is unlabelled (PCSat timed out; no replayed run). 61 instances
now (23 pfwnCSP, 38 CHC); `script/check_rcaml_dq_derived.sh --ghost-only` on that build: `DONE ... same=61 ... new=0`.

**Regenerated and relabelled 2026-11-21** (branch `rcamlexn4-1121`, an EC2 build of `ef82534215`,
`script/gen_rcaml_dq_derived.sh ghost` on `tacas2015/fold_div{,-e}.ml`, `--run-secs 60 --solve-secs 90`, Python z3
4.12.2, 1 run). RCaml now reads an assertion on a function that raises after its second argument with the function's
first application run at its own argument, so both instances changed. `safety_tacas2015_fold_div_ghost_sat.smt2`
stays `sat` (PCSat's solution re-verified, 43 clauses passed). `safety_tacas2015_fold_div_e_ghost_unsat.smt2` is
labelled `unsat` from a violating run written by hand, since RCaml answers `unknown` and prints none: `main 1 0` with
the one nondeterministic draw `0` (the list `[0]`, so `div 0 0` raises `DivisionByZero`, which escapes), replayed in
native OCaml 5.4.0 by `script/rcaml_replay.py`, where it is one of the `--self-test` runs (it agrees; the same run
printed with another exception disagrees). PCSat did not answer the instance in 300 s (3 runs, `check_solution` on).
`script/check_rcaml_dq_derived.sh --ghost-only` on that build: `DONE cached=61 same=61 ... new=0`.
