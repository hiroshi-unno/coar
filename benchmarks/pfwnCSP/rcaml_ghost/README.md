# RCaml-generated ghost-parameter instances (POPL 2013's extra parameters)

**What they are.** For an OCaml program, the constraint problem RCaml prints with ghost parameters on
(`config/solver/rcaml_ghost_printer.json`, with `ghost_effects` and without PCSat's preprocessing): an integer
parameter is inserted before every function-typed parameter, and at every call that passes a function there, a
fresh site whose value the constraint solver chooses as a function of the integer variables in scope (an `FN`
unknown `ghost_inst<N>`, written `declare-fnp`). This is the translation of Unno, Terauchi and Kobayashi, POPL 2013,
with which refinement typing is relatively complete for their language; with `ghost_effects` an effectful program's
operations get a ghost argument too, the ghost that POPL 2024's benchmarks wrote by hand. The problems are pfwnCSP
(functional unknowns, no universal) or, where RCaml's elimination resolved every site (a site with one candidate),
CHC; the CHC ones are in `benchmarks/CHC/rcaml_ghost/`, and this directory's `manifest.tsv` lists both. They are
named `<program path, non-alphanumerics as _>_ghost_<label>.smt2` (`__<k>` for the k-th assertion of a program with
several); the manifest's `source` column gives each instance's program by its path in this tree.

**Labels** (`manifest.tsv` here gives each one's evidence): `unsat` from a violating run of the program replayed in
native OCaml by `script/rcaml_replay.py`, following the run's recorded choices of any nondeterministic external such
as `external nondet_bool : unit -> bool = "unknown"` (the translation is sound, so a solution would type the
program); `sat` only from PCSat's solution re-verified clause by clause (the relative completeness of the ghost
encoding is argued, not proved, so a program's safety does not label its instance); otherwise `unlabelled`. A
solver's own `unsat` is recorded and is not a label. Ghosts at the functions that run a handler are not inserted
(RCaml's `ghost_skip_handler_sites`, on by default), which is why several safe POPL 2024 programs' instances are
answered `unsat` by PCSat: a solver's `unsat` is not a label.

Two labels are not reproduced by a regeneration at the defaults:
- `safety_tacas2015_fold_div_e_ghost_unsat.smt2` is `unsat` from a violating run written by hand, since RCaml answers
  `unknown` and prints none: `main 1 0` with the one nondeterministic draw `0` (the list `[0]`, so `div 0 0` raises
  `DivisionByZero`, which escapes), replayed in native OCaml by `script/rcaml_replay.py`, where it is one of the
  `--self-test` runs. A regeneration leaves this instance unlabelled.
- `pred_poly_ghost_free_bfs_simpl_unsat_ghost_unsat.smt2` (in `benchmarks/CHC/rcaml_ghost/`) needs `RUN_SECS=600`:
  its violating run is found only with more than the default 60 s.

**Which programs.** Those listed in `script/fetch/rcaml-dq.ghost`: the programs of `safety/tacas2015`,
`safety/simple`, `safety/ADTs` and `HFL/ocaml` on which RCaml without ghosts answers neither `valid` nor `invalid`,
the four POPL 2013 examples `safety/simple/ghost_*`, and the ghost-free copies of the POPL 2024 ARM programs
`safety/pred_poly/ghost_free_*` (without `ghost_free_amb_3_simpl_invalid`). Some listed programs print no instance
(the dump fails or times out, or no ghost is inserted); they stay listed so that a change that makes one print an
instance is reported as new.

**A cache, not a hand-kept set.** The instances are tracked only because their labels cost an RCaml run and a PCSat
run per program, and PCSat's answers move between runs.

**Is it current?** `script/check_rcaml_dq_derived.sh --ghost-only` re-dumps every listed program with today's
`main.exe` (`gen_rcaml_dq_corpus.py --encoding ghost --no-label`) and lists each instance that changed, disappeared or
is new, and the programs whose instances need relabelling; it ends with a `DONE` line.
`script/check_rcaml_dq_readback.sh` checks that every file reads back.

**How to regenerate.** From the repository root, with `main.exe` built and the `ocaml` toplevel on `PATH`:

```bash
script/gen_rcaml_dq_derived.sh ghost [LIST]
```

runs `gen_rcaml_dq_corpus.py --encoding ghost --run-secs 60 --solve-secs 90` on the programs LIST names (default: all
of `script/fetch/rcaml-dq.ghost`) and replaces their files and manifest rows here and in `benchmarks/CHC/rcaml_ghost/`
(`RUN_SECS`, `SOLVE_SECS` and `JOBS` in the environment change the limits and the number of parallel generator runs).
