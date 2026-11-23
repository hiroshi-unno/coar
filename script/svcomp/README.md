# SV-COMP 2026 Verification Tool


## Run all

```bash
./run_test_zip.sh
```

## Obtaining the dependency(llvm2KITTeL)
Clone the llvm2KITTeL that are registered as submodules.
```bash
git submodule update script/llvm2kittel_route/llvm2kittel/
```

## Build Instructions

```bash
# Run from the repository root

# 1. Build CoAR Base Image
docker build -t coar:latest .

# 2. Build SV-COMP 2026 Image
docker build -f script/svcomp/Dockerfile -t coar:svcomp .

# 3. Create self-contained zip archive of CoAR
docker run --rm -v $(pwd)/script/svcomp:/output -w /opt coar:svcomp zip -q -r /output/coar.zip coar

# 4. Build zipped CoAR tests
docker build -f script/svcomp/test_zip.Dockerfile -t coar:svcomp-zip-tester .
```

## Usage

### Running Verification

```bash
docker run --rm coar:svcomp \
  solver --property termination.prp /opt/coar/benchmarks/termination/hoge-1.c

docker run --rm coar:svcomp \
  solver --property unreach-call.prp /opt/coar/benchmarks/reach-safety/test-safe.c
```

`solver` is `helpers/solver_llvm2lts.sh` (below); the older `helpers/solver.sh`, which takes `--category`, stays
in the archive under its own name.

### Running Tests

```bash
# test before zip compression
docker run --rm coar:svcomp /opt/coar/smoketest.sh

# test after zip extraction
docker run --rm coar:svcomp-zip-tester ./smoketest.sh
```

`smoketest.sh` passes its arguments to `helpers/run_all.py`; `--solver-arg=ARG` (repeatable) adds an argument for the
solver. The llvm2lts frontend with the new Ptr2Arr (`lib/Ptr2ArrFC`) is tested with

```bash
./smoketest.sh --solver-arg=--frontend=llvm2lts --solver-arg=--ptr2arr=fc
```

`--ptr2arr=fc` (the default with the llvm2lts and direct frontends) is the new Ptr2Arr, and `C_Mod` uses its
`--wrap-integers`; `--ptr2arr=old` keeps the current Ptr2Arr, and SemanticAugmentor for `C_Mod`. The llvm2kittel
frontend takes only `old`, its default. Without `--frontend`, the termination and unreach-call tasks of the
category `C` go through llvm2lts and everything else through llvm2kittel. With `--ptr2arr=fc` the whole route is one
run of `bin/coar` under an Athena configuration (`-p cterm` for termination, `-p csafe` for unreach-call): the
script writes the configuration to the working directory as `<task>_athena.json` (the route, the category's reading of
the integers, clang 19 at `bin/llvm-19.1.7/bin/clang-19`, Frama-C's share directory, the MuVal configuration), and coar
runs the new Ptr2Arr, clang, llvm2lts or the direct frontend, and MuVal itself, leaving the intermediate files there.
So the image's `bin/coar` is built with Frama-C 33.0 and the LLVM 19 bindings; Frama-C's share directory is
`share/frama-c` (`FRAMAC_SITE_SHARE` names another place).

The direct frontend (`--frontend=direct`, CoAR reading the LLVM IR itself) takes the new Ptr2Arr only and refuses
`--ptr2arr=old`. With `--witness` its witnesses are written by `athena-witness` (`lib/athenaWitness`, looked for at
`bin/athena-witness`, `ATHENA_WITNESS` names another place) from the new Ptr2Arr's record, in format 2.1 for both
results. The Athena configuration then sets `witness`, and the lines CoAR prints after its verdict go to
`athena-witness --invariants`: after a `TRUE` the loop invariants and loop transition invariants, after a `FALSE`
the violating path's loop-head visits (assumption waypoints) and the function it ends in (which target is
chosen). CoAR prints them once the verdict's backend returns its evidence, which MuVal does not do yet. With
`--witness-invariants=pcsat`, when there are no lines, CoAR solves the IR again with PCSat for at most
`PCSAT_WITNESS_TIMEOUT` seconds (60 by default) on an unreach-call task, and the lines of its answer are used when
it gives the same verdict: after a `TRUE` with `pcsat_tbq_ar.json`, after a `FALSE` with `pcsat_wopp_tbq_ar.json`
(no preprocessing, whose elimination records no path); the result stays MuVal's.

## The rewritten C pipeline (`helpers/solver_llvm2lts.sh`)
`helpers/solver_llvm2lts.sh` is the SV-COMP counterpart of `script/termcomp/solver_llvm2lts.sh`: the new Ptr2Arr
(`lib/Ptr2ArrFC`), clang 19.1.7 and llvm2lts (`lib/llvm2lts`), then MuVal with a configuration per
property (`config/solver/svcomp/muval_athena_<property>.json`, the dashes as underscores; each began as a copy of
`muval_yesno.json` and has since been tuned for its property). It reads the property from the `.prp` file and
answers `TRUE`, `FALSE(<property>)` or `UNKNOWN` (the reason on stderr); the tool-info module reads all three.

| property | route |
| --- | --- |
| unreach-call | Ptr2Arr, llvm2lts `--property unreach-call`, `-p ltssafe` |
| termination | Ptr2Arr `--assume-safety`, llvm2lts `--property termination`, `-p ltsterm` |
| no-overflow | Ptr2Arr `--check-overflow`, `-p ltssafe` |
| valid-memsafety | Ptr2Arr `--memory-safety --violation-markers=reach-error --memtrack-nonterminating --memtrack-narrow` (Athena's `memtrack_guess` `By_component`): every check calls `reach_error`, one `ltssafe` run; `YES` gives `TRUE`; after a `NO` the checks are asked one at a time (valid-deref, valid-memtrack, valid-free; Athena's `memsafety_target`, Ptr2Arr's split markers with that check's as the error) and the first `NO` gives `FALSE(<check>)`; when none says `NO`, `FALSE(valid-memsafety)` (BenchExec scores it as unknown) |
| valid-memcleanup | Ptr2Arr `--memory-cleanup --violation-markers=split --memtrack-nonterminating`, the memcleanup marker as `reach_error`, `-p ltssafe` |
| no-data-race | Ptr2Arr `--check-data-race`: each access of a location two threads may share is checked against the other threads' pending accesses in an atomic region, a conflict calling `reach_error`; `-p ltssafe`; a program that creates no thread is `TRUE` |

Integers are read by default with `--integers=auto` (Ptr2Arr `--integers=auto`, the category C_Auto: bit-vectors where a
bitwise operation needs them, else mathematical integers reduced wherever Eva cannot show a value stays in range), and
for no-overflow with `--integers=c` (llvm2lts `--mode int-wrap-unsigned`, unsigned arithmetic wraps, a signed overflow
stops the execution as undefined, bit operations with a constant are read); `--integers=math` drops the wrap-around and the bit operations, and `--integers=bv` uses bit-vectors. The IR is read by CoAR's own LLVM frontend by default
(`--frontend=direct`, `lib/LLVMFront`); `--frontend=llvm2lts` translates it to T2 instead. The data model comes from
`--data-model=ILP32|LP64`, which the tool-info module passes from the task definition. All of it is one run of
`bin/coar` under an Athena configuration the script writes (`-p csafe`, `cterm`, `cnooverflow`, `cmemsafe`,
`cmemcleanup` or `cnodatarace`), so `bin/coar` is the one built with Frama-C 33 and llvm2lts. The tools are found where the
archive puts them, and `COAR_EXE`, `CONFIG_DIR`, `WORKING_DIR` (where CoAR runs), `FRAMAC_SITE_SHARE`, `CLANG19` and
`MUVAL_CONFIG` override them (`MUVAL_CONFIG` for every property); `KEEP_WORK=1` keeps the intermediate files. The archive's `bin/solver` links
this script. With `--witness` (which the tool-info module passes) it writes `witness.yml`, format 2.1, by
`athena-witness` from the new Ptr2Arr's record (`ATHENA_WITNESS` names another place). On the direct frontend the
Athena configuration then sets `witness` and MuVal runs under
the property's `config/solver/svcomp/muval_athena_<property>_witness.json` (unless `MUVAL_CONFIG` is given), and the lines CoAR
prints after its verdict, from MuVal's checked certificate, go to `athena-witness --invariants` (the certificate is given at
most 60 s, `certificate_budget_s`, and no more than what is left of 780 s of processor time, `certificate_cpu_deadline_s`,
so that a verdict decided near the 900 s limit is kept; past either the verdict comes without one): after `TRUE` the
loop invariants (unreach-call, no-overflow) and loop transition invariants (termination), after `FALSE` the
loop-head visits of the violating path and the function it ends in. A verdict without a certificate, the llvm2lts
frontend and the bit-vector reading give a witness without them. A result that needs a witness and gets none is
answered `UNKNOWN`, except those the SV-COMP 2027 rules score without one: a `TRUE` of valid-memsafety,
valid-memcleanup and no-data-race, and a valid-memtrack or valid-memcleanup violation. LLVMFront's cut points stay its default: with a
witness asked for, LLVMFront keeps every loop head among them, since the map locates a line at a loop through the loop
head's `!llvm.loop` metadata. unreach-call with a witness is the exception: there the cut points are the loop heads
alone (`"cut_points": ["Back_edges"]`), since on nonlinear loops the feedback set's problem was not answered where
the loop-head one was (a geometric series under a bounded counter, and a float interpolation loop).

The two routes are tuned under different rules. Without `--witness` any of the configuration may be changed for
more answers (the MuVal file, the PCSat chain, LLVMFront's, Ptr2Arr's and Athena's fields), even where the witness
lines are lost. With `--witness`, which the tool-info module always passes and so is what the competition runs, the
configuration must still produce a witness: the `_witness` file keeps `print_certificates` and `violation_sources`
(and its primal PCSat, `pcsat_fixpoint_witness.json`), the Athena configuration keeps `witness` and `work_dir`, and
LLVMFront keeps every loop head as a cut point and inlines none of the program's own functions. A change on that
route is checked by witnesses being written and confirmed by a validator, not by the answers alone. The LLVMFront
fields below are shared by both routes, so a change meant for one of them first separates them in the script.

For every property the direct frontend's configuration also inlines Ptr2Arr's `p2a_*` helper
functions (`passes.inline_helpers`; the program's own functions stay calls, so a witness still locates its
loops) and writes both choices between two values as a conditional term (`signedness_conversion` and
`conditional_value` = `Ite`), which keeps the problem MuVal is given small: on the witness route, 45 s, the
11-09 baseline's MuVal timeouts gave termination 99 of 125 against 85 and unreach-call 63 of 101 against 59,
no wrong answer; the conditional term loses three unreach-call tasks the copied form answers.  The other
properties (no-overflow, valid-memsafety, valid-memcleanup, no-data-race) take the same two choices since
2026-11-10, at the user's decision, before a measurement on them.  A program that calls `pthread_create`
is the exception for the conditional term only, and keeps the copied form (`Split`): in the 2026-11-10 full
run the two choices lost pthread-wmm's unreach-call tasks to the 60 s limit, and on 14 of them, three runs
each, the conditional term alone answered 0 of 42 and the helper inlining alone 42 of 42 (as many as neither,
at the same median time), so the helpers are still inlined there.  CoAR's defaults for these fields are unchanged.

Since 2026-11-17 unreach-call and no-overflow instead name a conditional value (`signedness_conversion` and
`conditional_value` = `Named`), and their MuVal configurations (plain and `_witness`) set
`definitional_binders_subst`, which substitutes the named definitions back before solving; termination's plain
configuration sets `havoc_summaries`, as its `_witness` twin already did.  The whole C set ran this way on the
witness route (60 s, 50 parallel) on 2026-11-17 with no wrong answer from either setting: unreach-call 2,069
and termination 1,145 correct, every answer with a witness.  That run was not an A/B of the two settings: on a
301-task sample the naming gained four tasks and lost two whose definitions it could not all substitute back
(`binders_left` > 0), and `havoc_summaries` gained pals and lost two Juliet tasks near the 60 s limit, its
second MuVal domain taking CPU time.  `binders_left` counts every quantifier block the substitution leaves,
the program's nondeterministic inputs among them, so it is the same number under `Ite`.  Since 2026-11-18 a
name's guard is the defining equation `x = ite(c, a, b)` and its variable is numbered apart from LLVMFront's
other fresh variables, so the substituted problem is the `Ite` problem itself, byte for byte: before, it was an
equivalent problem with every later variable renamed and each conditional written `ite(not c, b, a)`, and
on the 81 unreach-call tasks of the 2026-11-18 filler set `Named` had answered three tasks 2 runs of 3 that `Ite`
answered 3 of 3.  With the change those three are 3 of 3 under both, the 81 tasks give 59 answers under each,
and the FALSE tasks the counterexample search finds under `Named` stay found.

Since 2026-11-18 the direct frontend's configuration also sets `wrap_reduction` = `One_period` for every property: a
reduction modulo 2^N around a value known to lie within one period of the type's range (`__VERIFIER_nondet_int()`
assigned to an unsigned variable, a counter plus or minus one) is written as a choice between two linear terms rather
than a remainder, the same value on that interval. And the Athena configuration sets `allocation_counter` =
`Stopping_but_termination` on both frontends: for unreach-call and no-overflow, an allocation that no longer fits in a
region's integer indices ends the execution (Ptr2Arr `--allocation-counter-stops`) instead of restarting the counter,
which had given a block after a `malloc(INT_MAX)` the first block's index; termination keeps the cycle.

```bash
CLANG19=<clang-19> FRAMAC_SITE_SHARE=$(opam var share)/frama-c \
  COAR_EXE=$PWD/_build/default/main.exe CONFIG_DIR=$PWD/config WORKING_DIR=$PWD \
  script/svcomp/helpers/solver_llvm2lts.sh --property=<task>/../properties/valid-memsafety.prp --data-model=ILP32 task.c
```
