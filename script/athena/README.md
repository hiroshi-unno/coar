# Running Athena

Athena is CoAR's route for C programs: the new Ptr2Arr (`lib/Ptr2ArrFC`, on Frama-C), clang 19,
CoAR's LLVM frontend (`lib/LLVMFront`) or llvm2lts, then MuVal. It is one run of CoAR under an Athena
configuration. The scripts here run it in a container of the SV-COMP image, and the answers are the
submission's.

They do not reimplement the route. `run.sh` calls the image's SV-COMP wrapper
(`/opt/coar/helpers/solver_llvm2lts.sh`, a copy of
[`script/svcomp/helpers/solver_llvm2lts.sh`](../svcomp/helpers/solver_llvm2lts.sh)) unchanged. The wrapper
writes the Athena configuration, picks `-p` from the property, runs the memory-safety sub-property reruns
and the Halting side run, and writes the witness. `run.sh` gives it the property file and the limits. The
wrapper's header is the reference for what each property does.

| file | what it does |
| --- | --- |
| `compose.yaml` | a long-running container of the SV-COMP image with this checkout's `script/` and `benchmarks/` mounted |
| `run.sh` | one program or task, one property; prints the answer (run in the container) |
| `batch.sh` | many tasks, in parallel; scores the answers against the expected verdicts (run in the container) |
| `common.sh` | what the two share (sourced) |
| `task_info.py` | reads an SV-COMP task definition (`.yml`) |

## Setting up

Build the image from this checkout, in the two steps of `script/svcomp/README.md`. The second step starts
from `coar:latest`, so the first must come first:

```bash
docker build -t coar:latest .
docker compose -f script/athena/compose.yaml build        # script/svcomp/Dockerfile -> athena:latest
```

Both steps compile CoAR, so the first build takes a while. Then start the container:

```bash
mkdir -p ~/athena_results
docker compose -f script/athena/compose.yaml up -d         # container athena-solver-1
```

The container is `athena-solver-1`, working in `/root/coar`. Inside it, `script/` and `benchmarks/` are
this checkout's, mounted read-only, so an edited script needs no rebuild. The SV-COMP tasks are in
`benchmarks/upstream/sv-comp/c/`, the sv-benchmarks submodule, which must be checked out in this checkout.
`results/` is the host's `~/athena_results`, and anything written elsewhere in the container is lost with
it. The tools (CoAR, clang 19.1.7, Frama-C, athena-witness) are the image's. A change to the code or to
`config/` therefore needs both build steps again and `up -d`, which replaces the container.

`compose.yaml` reads three variables from the environment:

| variable | default | |
| --- | --- | --- |
| `ATHENA_IMAGE` | `athena:latest` | the image, e.g. a tagged older build `coar_svcomp:<commit>` (`up -d --no-build`, or `build` overwrites that tag) |
| `ATHENA_RESULTS` | `~/athena_results` | the host directory mounted at `results/`; it must exist |
| `ATHENA_MEM_LIMIT` | `16g` | the memory of the whole container, every run in it together |

`docker compose -f script/athena/compose.yaml down` removes the container.

## One run

```bash
docker exec -it athena-solver-1 script/athena/run.sh benchmarks/upstream/sv-comp/c/loop-acceleration/const_1-1.yml
```

The input is an SV-COMP task definition, whose `.yml` gives the program, its data model and the expected
verdict, or a C file (`.c`, `.i`) with `--property`. A path is read in the container, relative to
`/root/coar`. A file of your own goes under `results/` to be seen there:

```bash
docker exec -it athena-solver-1 script/athena/run.sh --property no-overflow --data-model ILP32 results/prog.c
```

The answer is one line on stdout:

| answer | meaning |
| --- | --- |
| `TRUE` | the property holds |
| `FALSE(<property>)` | it is violated; for `valid-memsafety` the sub-property (`valid-deref`, `valid-free`, `valid-memtrack`), or `FALSE(valid-memsafety)` when none could be named, which SV-COMP scores as unknown |
| `UNKNOWN` | no answer; the reason (a step declined the input, MuVal said MAYBE) is on stderr as `reason: …` |
| `TIMEOUT`, `OUT_OF_MEMORY` | the `--timeout` or `--mem` limit stopped the run |
| `KILLED(<status>)` | something else stopped it before it answered |

For a task, stderr also shows `expected: …`.

The properties, and the `-p` problem the wrapper gives CoAR for each:

| `--property` | `-p` | integers by default |
| --- | --- | --- |
| `unreach-call` | `csafe` | `auto` |
| `termination` | `cterm` | `auto` |
| `no-overflow` | `cnooverflow` | `c` |
| `valid-memsafety` | `cmemsafe` | `auto` |
| `valid-memcleanup` | `cmemcleanup` | `auto` |
| `no-data-race` | `cnodatarace` | `auto` |

`--property` also takes a `.prp` file. Given a name, `run.sh` writes SV-COMP's property text itself.

Options (`run.sh --help`):

| option | default | |
| --- | --- | --- |
| `--timeout S` | 900 | wall-clock seconds |
| `--mem SIZE` | `8G` | memory limit of the run, as `ulimit -v` (`--no-cap`: none of its own; the container's still holds) |
| `--witness` | off | writes `witness.yml` to the output directory |
| `--out DIR` | `results/` | the output directory |
| `--keep` | off | keeps the intermediate files in a fresh `DIR/work_<name>_<property>.*/` |
| `--data-model` | the task's, else `LP64` | `ILP32` or `LP64` |
| `--integers` | see the table above | `auto`, `c`, `math` or `bv` |
| `--frontend` | `direct` | `direct` (LLVMFront) or `llvm2lts` |
| `--floats` | `exact` | `exact`, `havoc` or `refuse` |
| `--debug` | off | the wrapper's progress on stderr |

The memory limit is on the address space. CoAR then stops with OCaml's `Out of memory`, which `run.sh`
reports as `OUT_OF_MEMORY`. The files a run leaves in `results/` are given to the owner of the host's
directory (the container runs as root).

## Looking inside a run

With `--keep`, the work directory holds:

- `athena.json`: the Athena configuration;
- `llvmfront.json`: LLVMFront's configuration;
- `answer.raw` and `answer.raw.err`: CoAR's output, with the certificate lines after the verdict;
- `steps/`: Ptr2Arr's output `*_Ptr2ArrFC.c`, its record `*_Ptr2ArrFC.p2a.json`, and the IR `*_direct.ll`
  or `*_llvm2lts.ll`;
- for memory safety, also the configurations of the sub-property reruns and of the Halting side run
  (`athena_*.json`, `steps_halting/`).

To repeat CoAR's run alone on the kept configuration, run it in the container from `/opt/coar`, where
the configurations' relative paths resolve:

```bash
docker exec -it -w /opt/coar athena-solver-1 bin/coar -c /root/coar/results/<work>/athena.json \
    -p csafe --c-data-model ILP32 /root/coar/benchmarks/.../prog.c
```

The wrapper's own knobs pass through the environment, which `docker exec -e` sets:
`P2A_AUTO_TIMEOUT` and `P2A_EVA_PRECISION` (Eva's budget and precision under `--integers auto`),
`MUVAL_CONFIG` (one MuVal configuration for every property, a path in the container, instead of
`/opt/coar/config/solver/svcomp/muval_athena_<property>.json`), `LLVMFRONT_FIELDS` (extra LLVMFront
fields), `HALTING_RUN=0` (no Halting side run) and `WITNESS_RERUN_S`.

## Many runs

```bash
docker exec -d athena-solver-1 script/athena/batch.sh -o results/loops -j 4 --timeout 120 \
    benchmarks/upstream/sv-comp/c/Loops.set
```

The inputs are task `.yml` files, `.set` files (globs of tasks, as in sv-benchmarks), `@FILE` (a file
with one input per line) or C files (with `--property`). Without `--property`, each task is run once per
property it names that Athena takes. Every `run.sh` option except `--out` is passed through. `-j` times
`--mem` should fit in `ATHENA_MEM_LIMIT`.

The result directory, on the host at `~/athena_results/loops`, holds:

- `batch.log`: the progress, one line per run;
- `runs/<n>/`: each run's `answer`, `stderr`, `seconds`, `rc`, and its witness or intermediate files;
- `runs.tsv`: which task and property `<n>` is;
- `results.tsv`: task, property, expected, answer, score, seconds;
- `summary.txt`: the counts, ending in `DONE`;
- `batch.pid`: while the batch runs.

The score reads the answer as SV-COMP does. A `FALSE` counts as correct only with the expected
sub-property. `UNKNOWN`, `TIMEOUT`, `OUT_OF_MEMORY`, `KILLED`, `FALSE(valid-memsafety)` and tasks without
an expected verdict count as unknown.

To stop a batch with every run it started:

```bash
docker exec athena-solver-1 bash -c 'kill -TERM -$(cat results/loops/batch.pid)'
```

`--resume` continues a stopped batch in the same directory.

Note that a single run's answer can be a draw: some tasks are answered in some runs and not in others,
and load on the machine changes which ones. Compare verdict counts over repeated runs, not one run per
task.

## Witnesses

With `--witness`, `witness.yml` (SV-COMP format 2.x) goes to the output directory, written by
athena-witness from Ptr2Arr's record. Some answers come without one, as the SV-COMP 2027 rules allow:
`TRUE` of `valid-memsafety`, `valid-memcleanup` and `no-data-race`, and `FALSE(valid-memtrack)` and
`FALSE(valid-memcleanup)`. To check a witness the way SV-COMP's validation does, use
[`script/svcomp/validation/validate.sh`](../svcomp/validation/validate.sh) on the host (after its
`setup.sh`).

## Elsewhere

- `test/ptr2arrfc/`: Ptr2ArrFC's own regression tests.
- `script/svcomp/`: the competition archive, its Dockerfile and the BenchExec definitions.
- `script/termcomp/`: the same arrangement (a compose file and scripts run in the container) for termCOMP.
