# aeval-nonterm: notes on the materialised programs

These are the 176 C programs of the aeval repository's `c_bench_nonterm/` (branch `term`, the submodule
`benchmarks/upstream/aeval`), added upstream between 2017-11-26 and 2017-12-05, beside the terminating `c_bench_term/`
that FreqTerm (Fedyukovich, Zhang and Gupta, CAV 2018) ships.  Every one is meant not to terminate.

- **One file is patched.** Upstream's `Swingers_false-termination_true-no-overflow-version-1.c` assigns `max`, which is
  never declared, so it does not compile; its transition-system twin `bench_nonterm/Swingers_...-version-1.smt2` and
  the other Swingers programs exchange `bob` and `samantha`, so the patch writes `samantha` for `max`.
- **A file name is not the label.** The names are those of the SV-COMP programs the files were taken or modified from:
  `..._true-termination-broken1` is a terminating program changed so that it no longer terminates, and
  `..._false-no-overflow` names an overflow property.  The expected verdict of every program is NO, with the evidence
  per program in `script/fetch/aeval-nonterm.expected`.
- **The reading is unbounded integers**, as for the twins in `bench_nonterm/` (over `Int`): a program such as
  `Cairo_nondet_false-no-overflow.c` decrements a negative counter forever, which wraps around under machine integers.
