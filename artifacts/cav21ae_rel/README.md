# CAV21 Artifact Evaluation: PCSat

We explain how to use PCSat, a pfwCSP constraint solver.
Technical details are explained in the following paper.

Hiroshi Unno, Tachio Terauchi, and Eric Koskinen. Constraint-based Relational Verification. CAV 2021.

The paper-time configuration and tool are in the Zenodo archive; this directory is kept current: it runs today's strongest version of the paper's own method, constraint-based relational verification by pfwCSP solving with PCSat, run under `config/solver/pcsat.json`, PCSat's default, and follows CoAR's current defaults in everything that is not that method.

The reference figures, the paper's Table 1, come from the artifact's own build (the paper-time tool in the Zenodo archive), not from today's version under CoAR's current defaults, so a run of this directory can differ from them (see "Reproducing Experimental Results"). Measured with this directory's run (three or more runs per file on 16-core cloud hosts): every file answers `sat` in every run, each within the paper's 600-second limit; 13 of the 20 rows are faster than Table 1 and six slower, among them four of the five rows whose benchmark differs from the paper's (listed below): `HalfSquareNI` takes about 2-3 minutes and `TS_GNI_hFF` and `TS_GNI_hTF` about 250-390 seconds. The four corrected TS-GNI rows are answered by PCSat's functional-assumption probe, which tries candidate definitions of the functional predicates and runs beside the main constraint solving; with that probe switched off they do not answer within 1200 seconds.

## Getting Started

### Using Dockerfile

1. Clone this repository (the image is built from the current source; the
   permanent version of this artifact is on Zenodo)

    ```bash
    git clone <this repository> coar
    cd coar
    ```

2. Build a docker image (about 30 min)

    ```bash
    sudo docker build -f artifacts/cav21ae_rel/Dockerfile -t cav21ae_pcsat .
    ```
    The build context is the repository root, not this directory, and BuildKit
    (the default since Docker 23.0) is required: `artifacts/cav21ae_rel/Dockerfile.dockerignore`
    beside the Dockerfile is what keeps this directory in the context.
    This will make a docker image tagged with `cav21ae_pcsat:latest`.

3. Run the image
    ```bash
    sudo docker run --rm -it cav21ae_pcsat:latest /bin/bash --login
    ```
    Now, you are ready to conduct experiments.

## Reproducing Experimental Results

The artifact is at `/home/opam/coar` in the container, and the paper is
`/home/opam/cav2021rel.pdf` (downloaded from
[here](https://www.riec.tohoku.ac.jp/~unno/papers/cav2021rel.pdf)).

Please run the following command.
```bash
cd /home/opam/coar/artifacts/cav21ae_rel
./exp.sh
```

This runs every benchmark of Table 1 in the paper
(`benchmarks/pfwnCSP/cav2021rel/`, each file named by its Table 1 row followed by
its true verdict, as in `TS_GNI_hFF_sat.clp`) under PCSat's default configuration,
`config/solver/pcsat.json`, with a time limit of 1200 seconds each, one at a time, and
prints one CSV row per benchmark, `file,verdict,seconds,iterations` (redirect it to keep it:
`./exp.sh > results.csv`). The run is `pcsat_1200` of corpus `cav21ae_rel` in the repository's
table of runs, `script/bench_runs.txt`, which `script/run_corpus.sh` runs through the shared runner
`script/run_bench.sh`; `script/run_corpus.sh --dry-run cav21ae_rel pcsat_1200` prints the command,
and `timeout=60 ./exp.sh` shortens the limit.

The image is built from the current source rather than from the 2021 revision
the paper used, so the numbers differ from Table 1, and the configuration does
too:

- **The `_hint` files.** For `TS_GNI hFT`, `TS_GNI hTT`, `TI_GNI hFT` and
  `SquareSum` (marked † in Table 1) the paper ran a variant of the benchmark
  with a small hint for invariant synthesis: `TS_GNI_hFT_hint_sat.clp`,
  `TS_GNI_hTT_hint_sat.clp`, `TI_GNI_hFT_hint_sat.clp`, `SquareSum_hint_sat.clp`. For the
  GNI files the hint is one extra clause stating a non-relational fact the
  invariant must imply (`x1 >= low1`); `SquareSum_hint_sat.clp` adds a weak
  relational fact and also replaces the sum of squares by a plain sum, so it
  is a different, linear program. `TI_GNI_hTT_hint_sat.clp` is a hinted variant
  the paper did not use. `exp.sh` runs both the plain files and the `_hint`
  files.
- **Special configurations.** The paper ran the benchmarks under
  configurations chosen per benchmark (`config/solver/pcsat_tb.json` and
  `config/solver/pcsat_tb_hyperprop{2,3,4}.json`, which start the predicate
  template at a hand-chosen size and coefficient bound; ‡ in Table 1 marks
  `ArrayInsert` and `SquareSum`, whose initial parameters were chosen by hand).
  Those configurations were deleted on 2026-11-03 (`pcsat_tb.json` stays for other users); restore the three
  hand-chosen ones with `git checkout c487f5553c -- config/solver/pcsat_tb_hyperprop{2,3,4}.json
  config/solver/dbg_pcsat_tb_hyperprop{2,3,4}.json`.
- **Encodings that differ from the paper's.** Five of the files `exp.sh` runs no
  longer encode what the paper's appendices give, because those encodings were
  unsound or trivial: in `TS_GNI_hFF_sat.clp` and `TS_GNI_hTF_sat.clp` copy 2's angelic
  loop could run forever, since no well-foundedness clause ranked it, so its
  loop-or-exit choice is now one functional predicate read both by the step
  clauses and by a new well-foundedness clause that also reads the prophecy
  variable (the property holds; the verdict is still `sat`, but the problem is
  harder); `SimpleTS_GNI1_sat.clp` and `SimpleTS_GNI2_sat.clp` encoded false
  properties unsoundly (copy 2's choice was two independent head
  disjunctions), and now encode programs whose loop may also decrement `x`, so
  that the property holds, in the same sound form (the paper's programs,
  encoded soundly, are `SimpleTS_GNI1_inc_only_unsat.clp` and
  `SimpleTS_GNI2_inc_only_unsat.clp`, both unsatisfiable); and
  `HalfSquareNI_sat.clp` now adds the loop counter (`y += i`), because the listing
  the paper copied keeps `y` at 0 (that version is
  `HalfSquareNI_trivial_sat.clp`). `TS_GNI_sat.clp`, the problem the four
  `TS_GNI` rows of Table 1 split by hand on `high1` and `high2`, and the variant
  `negative/TS_GNI_no_prophecy_unsat.clp` were made sound in the same way;
  `exp.sh` does not run them.

The default configuration now needs neither the hints nor hand-chosen
parameters: it answers the plain files as well as the `_hint` ones.
