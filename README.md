# CoAR: Collection of Automated Reasoners

* RCaml: A refinement type checking and inference tool for OCaml
* EffCaml: A software model checker for effectful OCaml programs and for tree-processing programs written as extended higher-order multi-parameter tree transducers (EHMTT)
* [Thrust: A refinement type checking and inference tool for Rust](https://github.com/coord-e/thrust)
* Athena: A software model checker for C
* MuVal: A fixpoint logic validity checker based on predicate constraint solving
* MuCyc: A fixpoint logic validity checker based on cyclic-proof search and proof refinement
* MuStrat: A fixpoint logic validity checker based on strategy synthesis
* PCSat: A predicate constraint solver based on CEGIS
* OptPCSat: An optimizing CHC solver based on predicate constraint solving
* HOMCSat: A SAT/QSAT/DQSAT/HOSAT solver based on higher-order model checking

An overview of the fixed-point logic solvers MuVal, MuStrat, and MuCyc for $`\mu`$CLP, HFL, QFL, and QHFL, along with the backend solver PCSat used in MuVal, is provided in [these slides](https://www.riec.tohoku.ac.jp/~unno/slides/epit2025.pdf). An overview of the verification methods for algebraic effects and handlers implemented in RCaml and EffCaml is available in [these slides](https://www.riec.tohoku.ac.jp/~unno/slides/chocola2025.pdf), and a summary of techniques for relational verification using PCSat and MuCyc can be found in [these slides](https://www.riec.tohoku.ac.jp/~unno/slides/vmcai2024.pdf). For a summary of some of the satisfiability and validity-checking problem classes supported by CoAR, please refer to [these slides](https://www.riec.tohoku.ac.jp/~unno/slides/ismvl2026.pdf).

## Contents

* [Installation](#installation)
* [Usage](#usage): running the tool, [which invocation do I want?](#which-invocation-do-i-want), reading the answer, configuration
* [Program verification](#program-verification): OCaml programs, tree-processing programs (EHMTT, XML types), C programs (LTL and CTL; safety and termination through LLVM IR, [Athena modes](#athena-modes)), probabilistic programs (pGCL and SGCL)
* [Transition system verification](#transition-system-verification): labeled transition systems (T2; temporal properties), integer transition systems of the Termination Competition, BTOR2 hardware models
* [Relational verification and hyperproperties](#relational-verification-and-hyperproperties): copies of transition systems, C programs and LLVM IR (`-p ltsrel`), OCaml programs by induction with lemmas, hand-written encodings, HyHorn's suite (k-safety and forall-exists)
* [Constraint solving](#constraint-solving): CHC and its extensions, CHC maximization, polynomial quantified entailments, SyGuS, regular expressions
* [Fixpoint logic](#fixpoint-logic): muArith and muCLP, QFL, HFL and QHFL
* [SMT](#smt): quantified and stochastic SMT
* [Higher-order model checking and Boolean satisfiability](#higher-order-model-checking-and-boolean-satisfiability): HORS, HOMCSat
* [Printing a problem instead of solving it](#printing-a-problem-instead-of-solving-it)
* [Artifacts](#artifacts), [References](#references), [Acknowledgements](#acknowledgements)

## Installation

### From source code

* Install opam2 (see [the official webpage](https://opam.ocaml.org/doc/Install.html)).
* Install ocaml-5.4.0:
  ```bash
  opam switch create 5.4.0
  ```
* Install the required packages, including dune (>= 3.10) (you may also need to install
  `libblas-dev`, `liblapack-dev`, `libmpfr-dev`, `libgmp-dev`, `libglpk-dev`, `libffi-dev`, and
  `pkg-config`):
  ```bash
  opam install . --deps-only
  ```
* Build:
  ```bash
  dune build main.exe
  ```
* Run:
  ```bash
  ./_build/default/main.exe -c <config_file> -p <problem_type> <target_file>
  ```
* Build and run in one step (slower than running the binary: see [Running the tool](#running-the-tool)):
  ```bash
  dune exec main -- -c <config_file> -p <problem_type> <target_file>
  ```
* Generate the documentation (to `_build/default/_doc/_html`):
  ```bash
  opam install odoc
  dune build @doc
  ```

### Required OCaml packages

* `dune` (>= 3.10)
* `core`
* `core_unix`
* `domainslib`
* `menhir`
* `ppx_deriving_yojson`
* `ocaml-compiler-libs`
* `ocamlgraph`
* `zarith`
* `z3` 5.1.0 or later (the version the tool is tested with; earlier versions answer some array
  questions wrongly). Building the `z3` package needs a C++ compiler with `<format>`, for example
  GCC 13 or later (`CC=gcc-13 CXX=g++-13 opam install z3` where the system compiler is older).
* `minisat`
* `libsvm` with some modification (https://github.com/hiroshi-unno/libsvm-ocaml.git)
* `camlzip`
* `apronext`

### External tools (optional)

Each is needed only by the backends or scripts named beside it. Paths are relative to the
repository root, from which the tool is run. A version in parentheses is the one the tool is tested with.

| tool | used by | where it is looked for | source |
| --- | --- | --- | --- |
| `hoice` (1.10.0) | the HoIce backend for CHC (`hoice.json`) | `./hoice`, else `PATH` | https://github.com/hopv/hoice |
| `horsat2` (0.95) | higher-order model checking with HorSat2 (`horsat2.json`, EffCaml's `effcaml.json`) | `./horsat2` | https://github.com/hopv/horsat2 |
| `trecs` (1.22) | higher-order model checking with TRecS (`trecs.json`, EffCaml's `effcaml_trecs.json`) | `./trecs` | |
| `ltl3ba` (1.1.3) | LTL verification of C programs (`-p cltl`) and of `-p ltsmucal`'s `(ltl ...)` on the default route | `./ltl3ba`, else `PATH` | https://sourceforge.net/projects/ltl3ba/ |
| `ltl2tgba`, `autfilt` (Spot 2.12.2) | deterministic parity automata of LTL formulas (`?Omega` queries of `-p pgcl`, `muval_ltl_universal.json`) and conversions of `-p ltsmucal`'s HOA automata (`autfilt`) | `./ltl2tgba`, `./autfilt`, else `PATH` | https://spot.lre.epita.fr/ |
| `polyqent` (0.0.15) | optional: the external PolyQEnt, kept as a baseline against CoAR's own polynomial-entailment encoder and to cross-check its answers (`muval_qfl_polyqent_deg*.json`, `portfolio_muval_qfl_polyqent_deg1_muval.json`); no default configuration uses it | `./polyqent/PolyQEnt` (the `path` field of its config) | https://github.com/ChatterjeeGroup-ISTA/polyqent |
| `polyqent_z3` | with `polyqent` only: the Z3 executable PolyQEnt runs (PolyQEnt itself runs the first `z3` on `PATH`; the wrapper puts this one first, so every environment runs one solver): the `z3` of the release CoAR links, 5.1.0 (e.g. `~/.opam/<switch>/bin/z3`) | `./polyqent_z3` (the `z3_path` field of its config; `null` leaves PolyQEnt to `PATH`) | https://github.com/Z3Prover/z3 |
| `optimathsat` (1.7.4) | bounds on posterior distributions in QFL, when enabled in the config | `./optimathsat.exe` | https://optimathsat.disi.unitn.it/ |
| `cvc5` (1.4.2) | a second opinion only: the `check_solution` certificate check (off by default) runs on Z3 and asks cvc5 again about a constraint Z3 left undecided, and PCSat asks it, at its defaults, about a sequence question Z3 left undecided and about a clause with a floating-point symbol; without cvc5 such a constraint is reported unchecked, never failed, and such a question stays undecided | `./cvc5`, else `PATH` | https://cvc5.github.io/ |
| `z3` (5.1.0, the release CoAR links) | the Z3 executable, beside the linked library: PCSat asks it, at its defaults, about the real relaxation of a clause with a floating-point symbol, and the `check_solution` check asks it again about a constraint left undecided; without it such a question stays undecided (Hoice also runs `./z3` when it exists) | `./z3`, else `PATH` | https://github.com/Z3Prover/z3 |
| `mathsat` (5.6.19) | optional: the MathSAT interpolation leaves of MuCyc's stochastic Horn solver (`mucyc_stochastic_horn.json`'s third search, the `_mathsat` single leaf); without it that search uses the strongest interpolant. MathSAT's license allows research and evaluation use only, so it is never shipped | `./mathsat`, else `PATH` | https://mathsat.fbk.eu/ |
| `yices-smt2` (Yices 2.7.0) | optional: the Yices interpolation leaf (`_yices`); without it the strongest interpolant is used | `./yices-smt2`, else `PATH` | https://yices.csl.sri.com/ |
| `bitwuzla` | optional: the Bitwuzla interpolation leaf of MuCyc over bit-vectors (`mucyc_or_mbp1_bv_bwz.json`), asked through its `get-interpolant` command, every answer checked by Z3; without it the next leaf is used | `./bitwuzla` | https://bitwuzla.github.io/ |
| `clang`, `llvm2kittel` | scripts that translate C programs to T2 transition systems | as set in each script | https://clang.llvm.org/, https://github.com/addmai/llvm2kittel/tree/svcomp2026 |
| `clang` 19 | compiling a C program to the LLVM IR that `-p llvm*` and `llvm2lts` read, and Athena's route (`-p cterm`, `csafe`, ...) | as set in each script; Athena: its configuration's `clang` (default `clang-19` on `PATH`) | https://releases.llvm.org/ (19.1.7) |
| `llvm2lts` | the competition scripts' route from LLVM IR to a T2 transition system (see [C programs and LLVM IR](#c-programs-and-llvm-ir)) | as set in each script | built from `lib/llvm2lts` with `script/llvm2lts/dune.sh` |

The **LLVM 19 OCaml bindings** (opam `llvm` at `19-shared` against an installed LLVM 19, or `19-static`
against the static libraries of the LLVM 19.1.7 release, as the competition archive is built) are an
optional dependency. With them, `dune build` includes the LLVM IR frontend behind `-p llvmsafe`,
`llvmterm` and `llvmconc` and the translations of Athena's route (`-p cterm`, `csafe` and the other C problems of
[Athena inside CoAR](#athena-inside-coar--p-cterm--p-csafe)), whose rewriting also needs **Frama-C 33** (opam
`frama-c`); without them everything else builds, and those problem classes refuse every input, naming what is
missing. No other problem class needs LLVM or Frama-C.

### Benchmarks from other sources

Benchmark sets that other groups publish are not copied into this repository. Some are git
submodules under `benchmarks/` (the CHC-COMP, SyGuS-Comp, Termination Competition and SV-COMP
repositories, `CHC/hopv`, `CHC/ADTRem`, `SGCL/bounds/diabolo` and the sources of the C termination sets);
fetch one with `git submodule update --init <path>`. The others are downloaded from their
publishers by `script/fetch_benchmarks.sh`, which checks every file against a pinned checksum
(`script/fetch/<name>.manifest`) and applies the few local fixes to upstream files as patches
kept beside the manifests:

```bash
script/fetch_benchmarks.sh               # list the names, destinations and what is present
script/fetch_benchmarks.sh materialised  # every set the examples and scripts here read
script/fetch_benchmarks.sh cav2015ltl    # one set
script/fetch_benchmarks.sh --verify cav2015ltl
```

Some sets are generated from their sources rather than downloaded, because their publishers ship the
encoders and not the `.hes` files: `script/gen_issy_hes.py` encodes the infinite-state
reactive-synthesis benchmarks (the `benchmarks/upstream/infinite-state-reactive-synthesis-benchmarks`
submodule) with issy, Spot's `ltl2tgba` and `rpgencode` into `benchmarks/muCLP/issy`, and
`script/gen_sprout_hes.sh` builds SPROUT (the `benchmarks/upstream/sprout` submodule) with a small patch
that writes its muCLP instances instead of solving them. The protocols of Sprout(A) (its PLDI 2026
artifact) are fetched by `script/fetch_benchmarks.sh sprouta`, and `script/gen_sprouta_hes.sh` writes
their muCLP instances in the same way. Each script's header says which tools it needs.

Many of the names `script/fetch_benchmarks.sh` lists are such generated sets: the script runs the
generator and checks every output against a pinned checksum (a manifest, or the generator's own
`script/fetch/<name>.pinned` list), so a changed tool or upstream is reported rather than measured.
What each needs beyond `curl`, `git`, `python3` and `sha256sum` (the SMT-LIB and quantified
SMT-LIB logics also need `zstd`):

- the T2 transition systems of the C termination sets (every name ending in `-t2`, and
  `termcomp-t2-assumed`, `fse2022-t2-floats-havoc`): Docker, since they are translated by
  CoAR's own LLVM route inside an image built from this repository (about 8 GB);
- the muCLP forms written by CoAR's printer (`*-direct-muclp`, `muclp-cav2015ltl`, `hors-aaai2025`,
  `popl14-games`): `main.exe` built first;
- `rethfl-aplas2020`: opam, to build the pinned ReTHFL and ml2hfl (`script/gen_rethfl_pcsp.sh --build`);
- `linarb-regen`: Docker (SeaHorn's published image) and z3; `sat-petite`: Python 2.7 for cnfgen 0.7.1;
  the PBES sets (`muclp-mcrl2-*`, `muclp-merc-pbes`): mCRL2's command-line tools for some sources;
- the converted probabilistic sets (`sar-oopsla25-pgcl`, `mrwth-pgcl`, `amber-pgcl`, `absynth-pgcl`,
  `exist-pgcl`, `koat-prob-pgcl`, `lazylexrsm-qhes`, `acn-popl18-qhes`, `takisaka-toplas21-qhes`,
  `takisaka-toplas21-requires`, `qvbs-dtmc-qhes`, `astnar-qhfl`, `pric3-cav20-qhes`, `qvbs-mdp-qhes`)
  and the `-p ltsmucal` specifications of the CAV 2015 LTL set (`cav2015ltl-mucal`): Python 3 only
  (3.8 or later for `gen_probprog_pgcl.py` and `gen_mrwth_pgcl.py`); each fetches its source set first.

One source cannot be downloaded by a script: `wang21-pldi21`, the PLDI 2021 replication package
(doi:10.1145/3410310), whose host refuses automated clients and whose 8.6 GB zip may not be
redistributed. Download the zip by hand from <https://dl.acm.org/do/10.1145/3410310/full/> to
`~/Downloads/pldi21main-p645-p-artifact-accepted.zip` (or set `WANG21_ZIP` to its path), then run
`script/fetch_benchmarks.sh wang21-pldi21`, which extracts only the programs it needs. The `.hes` sets of the reactive-synthesis
games (`script/gen_issy_hes.py`, `gen_sweap_hes.py`, `gen_temos_tslmt.py`, `gen_ltlt_issy.py`,
`gen_gensys_hes.py`, `gen_lustre_hes.py`) are written by running those scripts after fetching their
sources, since they need issy built (`script/gen_issy_hes.py --build DIR`).

CoAR also has its own encoder of the same games, an alternative to issy's `--encode-muclp`:
`script/issy_llissy_to_hes.py` reads the LLissy text that `issy --compile` writes from an `.issy` source and
writes a `.hes` file for `-p muclp`. It needs issy (to compile the source) and, for specifications that need an
omega-automaton, Spot's `ltl2tgba` (`--ltl2tgba PATH`, the environment variable `LTL2TGBA`, `./ltl2tgba` or
`PATH`); it exits 2 for a source it does not handle. Run the output with the default configuration or
`config/solver/muval.json`; the answer is `valid` when the system player wins.

```bash
issy --compile game.issy > game.llissy
script/issy_llissy_to_hes.py game.llissy -o game.hes
./_build/default/main.exe -c ./config/solver/muval.json -p muclp game.hes
```

### Optional: the MIP libraries

`lib/MIP` needs the ocaml-lp modeling library `lp`, and `lib/MIPSolver` needs
`lp` and its free GLPK binding `lp-glpk`. They are optional dependencies of `CoAR.opam`, which
`opam install . --deps-only` does not pull in, and the libraries are declared `(optional)`, so without
them `dune build` simply skips these libraries and everything else builds. Add them with
`opam install lp lp-glpk` (`lp-glpk` needs the GLPK C library). The commercial Gurobi engine is
optional on top: `lib/MIPSolver/gurobi` is built only where `lp-gurobi` is installed (it also needs a
Gurobi installation and license), and otherwise `lib/MIPSolver` builds with an engine that answers a
Gurobi request with an error.

### With Docker

```bash
docker pull ghcr.io/hiroshi-unno/coar:main
```

or

```bash
sudo docker build -t coar .
```

The Dockerfile packages the CoAR executable, configurations, OCaml runtime library and Z3/Apron shared libraries. The license texts of the redistributed third-party code (Z3, Apron, the OCaml library and, when included, cvc5) are in `/root/coar/licenses/`. External backends such as Hoice, PolyQEnt, TRecS, HorSat2, OptiMathSAT and the standalone Z3 executable require separate installation. cvc5 is also omitted by default; add `--build-arg WITH_CVC5=1` to install its static release binary (version `CVC5_VERSION`, default 1.4.2) into `/root/coar`, which is on `PATH`.

This image (the root `Dockerfile`, tagged `coar` above and `coar:latest` by the competition builds) is built without LLVM 19's OCaml bindings and without Frama-C, so the direct LLVM frontend and Athena's route are not in it: `-p llvmsafe`, `llvmterm` and `llvmconc`, and the C problems of Athena's route (`-p cterm`, `csafe`, `cmemsafe`, `cnooverflow`, `cmemcleanup`, `cnodatarace`, `ctermmemsafe`), refuse every input. The competition images build CoAR again with the bindings (`llvm.19-static`): use `script/svcomp/Dockerfile` or `script/termcomp/Dockerfile` and their scripts (see "The competition scripts" below) for the direct route, or build CoAR yourself with the bindings installed. Both have LLVM 19's bindings, clang 19 and Frama-C, so every `-p` above runs in either; they differ in the competition's own tools. The SV-COMP image adds the witness writers, a stand-alone llvm2lts and cvc5 (choose it for SV-COMP-style C programs, for witnesses, or when unsure); the termCOMP image adds its-conversion (choose it for termCOMP's Integer Transition Systems, `.ari` and `.koat`). Both build on the image above, e.g. the SV-COMP one:

```bash
sudo docker build -t coar:latest .
sudo docker build -f script/svcomp/Dockerfile -t coar:svcomp .
docker run --rm -it -v "$PWD/benchmarks:/inputs:ro" coar:svcomp
```

The container starts in `/root/coar`, where relative configuration paths resolve. After the local build above, start an interactive shell with your inputs mounted:

```bash
docker run --rm -it -v "$PWD/benchmarks:/inputs:ro" coar
```

Inside that shell, run `main.exe -c config/solver/<config>.json -p <problem> /inputs/<input>`. The image has none of the programs of [External tools](#external-tools-optional) (cvc5 only when built with `WITH_CVC5=1`), so choose an in-process configuration, one that starts no other executable; [config/solver/README.md](config/solver/README.md#files-that-start-an-external-program) lists the ones that do not qualify and the tool each needs.

## Usage

### Running the tool

Every invocation has the same shape:

```bash
./_build/default/main.exe -c <config.json> -p <problem> <input>
```

`dune exec main -- -c <config.json> -p <problem> <input>` runs the same program, but every call first
has dune bring the build up to date (rebuilding whatever changed since the last build). Even with
nothing to rebuild that check takes seconds (about 5 s here, against 0.1 s for the binary to start),
so run the binary when running many inputs.

**Run it from the repository root.** Configurations reference other configurations by relative
path, and some backends look for external tools in the working directory (see
[External tools](#external-tools-optional)), so a run started elsewhere fails even when `-c` is
given as an absolute path. Temporary files
(`temp_*.smt2`, `output_graph_*.dot`) are written to the working directory for the same reason.

`-c` and `-p` must be compatible: each backend implements a subset of the problem classes, and an
unsupported pair is refused up front rather than failing later. The default `-p` is `muclp`; the
default `-c` depends on the problem class: `./config/solver/portfolio_muval_ppm_mustrat_muval_ppm.json`
(MuVal with the parity-progress-measure reduction for 10 s, then MuStrat for 60 s, then MuVal with that
reduction again) for `muclp` and `pltsterm`, the two classes it was measured on,
`./config/solver/portfolio_muval_qfl_native_deg1_muval.json` (MuVal's QFL solver with CoAR's own
Farkas/Handelman encoder of the template constraints -- PolyQEnt's certificates, built in CoAR, with Putinar's
sum-of-squares multipliers as a last stage -- solved by Z3, then MuVal with PCSat when that gave no definite answer; PolyQEnt itself is not needed by the default) for `qfl`,
`pgcl` and `sgcl`, `./config/solver/pqe.json` (the same encoder on its own) for `pqe`, `./config/solver/pcsat.json`
(PCSat) for `chc`, `pcsp` (and the other names of that class, such as `dqpcsp`), `sygus` and `ltsrel`, and,
for the classes MuVal does not take, the configuration the table below names: `homcsat.json` for `sat`, `qsat`,
`dqsat` and `hosat`, `mucyc.json` for `smt` and `btor2`, `trecs.json` for `homc`, `optpcsat_nc_pcsat_improver.json`
for `chcmax`, `rcaml.json` for `ml`, `muval_hfl.json` for `hfl` (every order), `muval_qhfl.json` for `qhfl`, `athena.json` for the C classes (`cterm`,
`csafe`, ...) and `printer.json` for `xmltype` (all under `./config/solver/`); `./config/solver/muval.json` for the
others.
`main.exe -help` lists each default with its classes.

### Which invocation do I want?

The sections below are grouped by problem class, each with its backends. This table routes from
what you have to the `-p` name, the file extension, a typical configuration and the section:

| you have | `-p` | file | typical `-c` | section |
| --- | --- | --- | --- | --- |
| an **OCaml** program with refinement-type annotations, including algebraic effects and handlers and delimited control (`shift`/`reset`) | `ml` | `.ml` | `rcaml.json`, or a GSpacer/Spacer variant | [RCaml](#ocaml-programs-with-rcaml) |
| an **OCaml** program with algebraic effects and a temporal specification as a tree automaton | `ml` | `.ml` | `effcaml.json` (HorSat2), `effcaml_trecs.json` (TRecS) | [EffCaml](#ocaml-programs-with-effcaml) |
| a **C** program and an LTL property | `cltl` | `.c` | `muval.json` | [C programs](#c-programs) |
| a **C** program and a CTL property | `cctl` | `.c` | as above | [C programs](#c-programs) |
| **LLVM IR** compiled from a C program by clang 19, asking unreach-call safety or termination | `llvmsafe`, `llvmterm` (bit-vectors: `-c config/solver/muval_yesno_llvmfront_bv.json`, whose `frontend.llvmfront` is `config/llvmfront/bv.json`) | `.ll`, `.bc` | `muval_yesno.json` | [C programs and LLVM IR](#c-programs-and-llvm-ir) |
| **LLVM IR** of a C program that creates threads, asking global deadlock-freedom and, per thread, termination without fairness | `llvmconc` | `.ll`, `.bc` | `muval_yesno.json` | [The direct route](#the-direct-route) |
| a **C** program, asking unreach-call safety, termination or memory safety, read through LLVM IR in one command | `csafe`, `cterm`, `cmemsafe`, `cnooverflow`, `cmemcleanup`, `cnodatarace`, `ctermmemsafe` | `.c`, `.i` | `athena.json`, or the mode for the program's reading of C | [Athena inside CoAR](#athena-inside-coar--p-cterm--p-csafe), [Athena modes](#athena-modes) |
| a **C** program as the software-verification and termination competitions pose it (unreach-call, termination, overflow, memory safety) | a wrapper script, not `-p` | `.c`, `.i` | chosen by the script | [C programs and LLVM IR](#c-programs-and-llvm-ir) |
| a **T2** transition system, asking termination / non-termination / safety / non-safety, or whether every / some run visits its `BUCHI` locations infinitely often | `ltsterm`, `ltsnterm`, `ltssafe`, `ltsnsafe`, `ltsbuchi`, `ltsexbuchi` (bit-vectors: a configuration with `t2_integers` `Bit_vector`, e.g. `muval_bv.json`) | `.t2` | as above | [Labeled transition systems](#labeled-transition-systems) |
| the same, answered interactively | `ltsterminter` | `.t2` | `muval_prove.json` | [Interactive mode](#interactive-conditional-non-termination-verification) |
| a **temporal property** of a T2 transition system (or a C / LLVM IR program): modal mu-calculus, CTL, LTL, `BUCHI` locations, or an omega-automaton in HOA format | `ltsmucal` | `.mucal` | `muval.json` | [Temporal properties of transition systems](#temporal-properties-of-transition-systems) |
| a **relational property** of copies of T2 transition systems, C programs or LLVM IR -- one program or different ones (k-safety, co-termination, generalized non-interference, any forall-exists property of their final states) | `ltsrel` | `.rel` | `pcsat.json` | [Copies of transition systems](#copies-of-transition-systems) |
| a **relational property** of an **OCaml** program's functions (equivalence of two functions, commutativity of one), with lemmas | `ml` | `.ml` | `rcaml_mucyc_relational.json` | [OCaml programs, by induction with lemmas](#ocaml-programs-by-induction-with-lemmas) |
| a **hyperproperty** (k-safety or forall-exists) of a transition system with observation points, as a hand-written encoding or a HyHorn specification converted by `script/hyhorn_to_pcsp.py` | `pcsp` | `.clp`, `.smt2` | `pcsat.json` | [Relational verification and hyperproperties](#relational-verification-and-hyperproperties) |
| an **integer transition system** in the Termination Competition's SMT-LIB2 format, asking termination / non-termination | `pltsterm`, `pltsnterm` | `.smt2` | `muval.json`, `mustrat.json` | [Integer transition systems](#integer-transition-systems-of-the-termination-competition) |
| a **BTOR2** word-level hardware model, asking whether a bad state is reachable | `btor2` | `.btor2`, `.btor` | `mucyc.json`, `spacer.json`; the answer is the Hardware Model Checking Competition's (`sat` = a bad state is reachable) | [BTOR2](#btor2-hardware-models) |
| **constrained Horn clauses** or any class of the (D)QpCSP hierarchy | `chc`, `pcsp`, `qchc`, `dqchc`, `qechc`, `dqechc`, `qpcsp`, `dqpcsp`, `pfwcsp`, `pfwncsp` — **one problem class under many names** | `.smt2` (also gzipped, `.smt2.gz`), `.clp` | `pcsat.json` | [CHC and its extensions](#chc-and-its-extensions) |
| the same, but maximizing an objective | `chcmax` | `.smt2` | `optpcsat_*.json` | [CHC maximization](#chc-maximization) |
| a system of **polynomial quantified entailments** in PolyQEnt's input language | `pqe` | `.smt2` | `pqe.json` | [Polynomial quantified entailments](#polynomial-quantified-entailments) |
| the same, solved by cyclic-proof search | `chc` | `.smt2` | `mucyc*.json` | [Other backends](#other-backends-mucyc-spacer-and-hoice) |
| a **SyGuS** synthesis problem (INV, CLIA, or a regular expression) | `sygus` | `.sl` | `pcsat_*.json` | [SyGuS](#syntax-guided-synthesis), [regular expressions](#regular-expression-synthesis) |
| a **fixpoint logic** formula (muArith, muCLP) | `muclp` | `.hes` | `muval_*.json`, `mucyc*.json`, `mustrat*.json` | [muArith and muCLP](#muarith-and-muclp) |
| the same, answered interactively | `muclpinter` | `.hes` | `muval_prove.json` | [Interactive mode](#muval-interactive-conditional-mode) |
| a **quantified SMT** formula | `smt` | `.smt2` | `mucyc*.json`, `mustrat*.json`, `z3_smt.json` | [Quantified SMT](#quantified-smt) |
| a **probabilistic** fixpoint formula, or a pGCL / SGCL program | `qfl`, `pgcl`, `sgcl` | `.qhes`, `.pgcl`, `.sgcl` | `muval_*.json` | [QFL](#qfl), [pGCL and SGCL](#probabilistic-programs-pgcl-and-sgcl) |
| a **fixpoint logic** formula in SMT-LIB2 syntax with `mu` and `nu` marker constants, such as the problems generated from TLA+ specifications | `muclp` | `.smt2` | `muval_*.json`; `muval_tla.json` for the TLA+ problems | [SMT-LIB2 fixpoint form](#smt-lib2-fixpoint-form) |
| a **higher-order fixpoint** formula (HFL), or a quantitative one (QHFL) as an OCaml program in an expectation mode | `hfl`, `qhfl` | `.in`, `.hfl`, `.ml` (`hfl`); `.ml` (`qhfl`) | `muval_hfl.json`, `muval_qhfl.json` | [HFL and QHFL](#hfl-and-qhfl) |
| a **SAT / QSAT / DQSAT / HOSAT** instance | `sat`, `qsat`, `dqsat`, `hosat` | `.dimacs` or `.cnf`, `.qdimacs`, `.dqdimacs`, `.hosat` (the first three also gzipped, e.g. `.cnf.gz`) | `dbg_homcsat.json` | [HOMCSat](#sat-qsat-dqsat-and-hosat-with-homcsat) |
| a **higher-order model checking** problem | `homc` | `.hrs`, `.hors` | `trecs.json`, `horsat2.json`, also `effcaml.json` | [Higher-order model checking](#higher-order-model-checking) |
| a **tree-processing program** written as an (extended) higher-order multi-parameter tree transducer | `homc` | `.hmtt`, `.ehmtt` | `effcaml.json`, `effcaml_trecs.json` | [EffCaml: tree-processing programs](#tree-processing-programs-with-effcaml) |
| an **XML type** (regular tree expression type definitions), to be **translated** into the tree automaton a `.hors`/`.hmtt` file takes | `xmltype` | `.xt` | `printer.json` (the only backend that accepts it) | [XML types as tree automata](#xml-types-as-tree-automata) |
| a SAT/QSAT/HOSAT, SMT, CHC or pCSP, SyGuS, fixpoint-logic (muCLP, QFL, pGCL, SGCL, HFL), C, transition-system or BTOR2 input, to be **printed** in the form a backend would receive rather than solved | as above | as above | `printer.json`, `printer_smt2.json` (as read), `printer_pp.json`, `printer_smt2_pp.json` (preprocessed) | [Printing](#printing-a-problem-instead-of-solving-it) |

The input is dispatched on its **extension**, so a file with the wrong one is refused rather than
guessed at.

### Reading the answer

**Answers go to stdout and diagnostics to stderr**, so `2>/dev/null` leaves the result alone. The
forms differ by backend:

| form | example | meaning |
| --- | --- | --- |
| verdict and iteration count | `sat,2` | satisfiable, found after 2 CEGIS iterations |
| verdict, iterations, exchange counts | `valid,5,5\|2` | MuVal running its primal (prove) and dual (disprove) solvers in parallel: valid; 5 CEGIS iterations of **whichever side answered first** (the output does not say which, and a `valid` can come from either, the dual's refutation being flipped); the primal side sent bounds 5 times and the dual side 2 times |
| a verdict alone | `valid`, `sat` | backends that report no iteration count, such as MuStrat, MuCyc, Spacer and EffCaml |
| a word | `YES` / `NO` / `MAYBE` | for transition systems (`-p lts*`, `pltsterm`, `pltsnterm`), LLVM IR (`-p llvm*`) and C programs on Athena's route (`-p cterm`, `csafe`, ...) |
| `UNSAFE`, `UB-DEPENDENT` | | Athena's route only: `-p ctermmemsafe` answers `UNSAFE` when a memory-safety violation is reachable; the three-valued reading of undefined behavior answers `UB-DEPENDENT` when the property holds if every undefined operation traps and fails under some compilation that exploits one ([Athena modes](#athena-modes)) |
| `unknown`, `timeout` | | **ordinary answers, not errors** — the tool ran and did not decide |

A sequential portfolio configuration (`portfolio_*.json`, the default for `muclp`, `pltsterm`, `qfl`, `pgcl` and `sgcl`)
runs its stages one after another and prints exactly the line of the stage that answered, in that
backend's form.

The counts after a verdict are **not reproducible across runs of one binary**: every fresh variable
is drawn from one counter and collections of terms are ordered by the names inside them, so an
unrelated change, or simply the memory layout of the process, reorders what the SMT solver is asked
and it answers differently. On some inputs even the verdict is a draw — the run answers in seconds
or not at all. Treat the verdict as the result and the numbers as diagnostics. In the examples
below, an answer is shown as a comment on the line after its command.

Exit status is `0` when the tool produced an answer, including `unknown` and `timeout`. A non-zero
status means the tool itself failed; a run stopped by an external `timeout(1)` gives `124`.

### Configuration

**Behavior is driven by the JSON configuration, not by command-line flags.** `config/solver/` holds
the entry points and each references the components it uses — a coordinator, a synthesizer, a
qualifier generator, a validator, a resolver, templates — so a configuration is a small tree of
files rather than one file.

How a frontend reads the **integers** of its input is one of these configuration choices, never a
problem name: a T2 transition system is read over mathematical integers or over bit-vectors as its
solver configuration's `t2_integers` says, and LLVM IR as the `integers` of the file its `frontend.llvmfront` names says
(see [Bit-vector reading](#bit-vector-reading)).

A `dbg_` prefix means the same configuration with tracing switched on throughout its tree; the
`dbg_` PCSat configurations additionally check the solution they produce, re-verifying a model
against the original constraints and a refutation against its recorded derivations, and printing a
`(sat-check …)` or `(unsat-check …)` report. That is the way to ask the tool to check itself.

### Command-line flags

Besides `-c`, `-p` and `-v`, the command line takes two flags, each for information the input
does not carry and no configuration can choose:

* `--btor2-witness stdout|PATH` — with `-p btor2`, write a counterexample in the BTOR2 witness
  format for a `sat` answer, either to standard output (where it replaces the `sat` line, which is
  its own first line) or to the file `PATH` (with `sat` on standard output); `btorsim -c MODEL
  WITNESS` checks it. Off by default, and then no witness is computed. Whether a `sat` whose witness cannot be
  built is still answered is the configuration's `frontend.btor2_unwitnessed` (below).
* `--c-data-model LP64|ILP32` (default `LP64`) — with the C problems of Athena's route (`-p cterm`,
  `csafe`, `cmemsafe`, `cmemcleanup`, `cnooverflow`, `cnodatarace`, `ctermmemsafe`), the data model the task states.
  It is what clang compiles the program for (`-m64` or `-m32`), the rewriting's data model and, on the llvm2lts route,
  the translator's; the LLVM frontend's own configuration field `data_model` (default `Auto`: the model of the module's
  target triple) is not set by the flag, so on the direct route, at `Auto` (every file in `config/llvmfront/`), the
  frontend reads the model clang compiled for, and with `-p llvmsafe`, `llvmterm` or `llvmconc` the flag does not apply
  and that field alone decides (`LP64` or `ILP32` there refuses a module compiled for the other).

### Frontend choices in the configuration

How an input is read before it is solved is the **`frontend` member** of the backend configuration
given with `-c` (MuVal, MuCyc, MuStrat, PCSat, SPACER and Printer hold one; every other
backend reads the defaults). Every member has a default, the tool's reading when nothing is said,
and a configuration file states only the members that differ, e.g.

```json
["MuVal", { "frontend": { "t2_block_reading": ["Simultaneous"] } }]
```

which is `config/solver/muval_t2_simultaneous.json`. For a portfolio, each stage's configuration
holds its own `frontend`, since each stage reads the input in its own run.

| member | values (default first) | with |
| --- | --- | --- |
| `t2_block_reading` | `Sequential`, `Simultaneous` | every T2 file |
| `c_wide_nondets` | `Sign_bounded`, `Width_bounded` | C programs (`-p cltl`, `cctl`, C copies of `ltsrel`) |
| `omega_translation` | `Syntactic`, `Product` | `-p pgcl`, an `?Omega` query |
| `omega_equations` | `Dep`, `Plain` | `-p pgcl`, an `?Omega` query |
| `rel_choice` | `With_prophecy`, `Without_prophecy` | [`-p ltsrel`](#copies-of-transition-systems) |
| `rel_variables` | `Observable`, `All_variables` | [`-p ltsrel`](#copies-of-transition-systems) |
| `btor2_unwitnessed` | `Answered`, `Withheld` | `-p btor2` with `--btor2-witness` |
| `llvmfront` | none, or a file path | `-p llvmsafe`, `llvmterm`, `llvmconc` |

* `t2_block_reading` — how the assignments of a T2 block (`FROM: ...; ... TO: ...;`) are read.
  `Sequential` is T2's own reading, each on the state the previous one left, under which
  `x := y; y := x;` sets both to `y`. `Simultaneous` reads every right-hand side on the state the
  block is entered in, all taking effect at once, so the same block swaps `x` and `y`; this is how
  LTL-VerP's transition systems (`ltsbuchi`, `ltsexbuchi`) are written. The format does not say which
  one a file means, so the configuration is the user's statement; it applies to every T2 file the
  user names (the input, or the program of a `.mucal` or `.rel` specification) and to no
  translation CoAR makes itself. A block that assigns a variable twice, or whose `assume` reads a
  variable an earlier assignment of the block wrote, has no simultaneous meaning and is refused; a
  `nondet()` is a fresh value in either reading. Blocks where no assignment reads a variable
  assigned before it read the same either way.
* `c_wide_nondets` — `Width_bounded` bounds the results of 32- and 64-bit `__VERIFIER_nondet_*` by
  their width in the C front end; `Sign_bounded` leaves an unsigned one only `x >= 0` and a signed
  one unbounded. The default is `Sign_bounded` because the bounds cost solver time and rarely
  matter, so a property that depends on the upper bound of an `int` needs `Width_bounded`.
* `omega_equations` — with `-p pgcl` and an `?Omega[...]` query, which equations the translation
  against the parity automaton generates: one per reached (loop, automaton state, least priority
  seen) (`Dep`), or one per every such triple (`Plain`). Both give the queried function the same
  value (the extra equations are unreachable from it); `Plain` exists to measure the size of the
  unrestricted translation. With `-v` the translation prints one line,
  `omega translation: mode=M equations=N time=T states=Q d=D`, on standard error.
* `omega_translation` — with `-p pgcl` and an `?Omega` query, how the program and the deterministic
  parity automaton of the formula become a QFL system: `Syntactic` is the syntactic translation (one
  equation per loop and automaton index reached), `Product` the product of the program's control
  graph with the automaton (one equation per reachable pair of node and automaton state). Both
  systems have the same value; the choice exists to compare their size and the solver's behavior
  on them. With `-v` the front end prints the size
  and the translation time of the system it built. `-p pgcl` is solved by MuVal; its default
  configuration is a portfolio of MuVal stages, so a choice other than the default is stated in
  each stage.
* `rel_choice` — with `-p ltsrel`, `Without_prophecy` generates the existential copies' choice
  functions without the prophecy variables that predict the universal copies' final values, so
  that a choice sees only its own copy's state. The encoding is then incomplete (a property that
  holds may be answered `unsat`); it exists to compare with the complete one, `With_prophecy`.
* `rel_variables` — with `-p ltsrel`, `All_variables` keeps every variable of a copy written in C or
  LLVM IR in the generated unknowns. By default (`Observable`) such a copy's translation is cut
  down first: registers the property cannot observe, copies of an input taken on the first step,
  paths that are never enabled and, in a universal termination-insensitive copy, paths into a
  location that reaches no final state are removed. The property is the same either way; the choice
  exists to compare the two.
* `btor2_unwitnessed` — with `-p btor2` and `--btor2-witness`, `Withheld` prints no answer rather
  than a `sat` whose witness cannot be built (an array value to write, a trace longer than 256
  steps, a query the solver does not settle). `script/hwmcc/bin/` runs the tool this way as
  `<script> <model> <certificate>`, with `config/solver/spacer_btor2_withheld.json` and
  `mucyc_btor2_withheld.json`.
* `llvmfront` — with `-p llvmsafe`, `llvmterm` or `llvmconc`, the LLVM IR
  frontend's own JSON configuration file: how integers are read (mathematical, modulo 2^N, ...),
  what undefined behavior does to an execution, the data model, and which LLVM passes run before
  the translation. The files are in `config/llvmfront/`; without the member every field is at its
  default (the `[@default]`s of `lib/LLVMFront/config.ml`; `config/llvmfront/llvmfront.json` states
  the main ones). `config/solver/muval_yesno_llvmfront_<file>.json` and the `printer_` and `pcsat_`
  files named the same way are the combinations the competition wrappers use;
  `script/solver_config_with.sh BASE '"frontend": {"llvmfront": "FILE"}'` prints such a copy for a measurement.
  Athena's route names its own LLVM frontend file in the Athena configuration (`llvmfront`).

**Athena's reading of signed overflow** is the Athena configuration's own `signed_overflow`, with
`-p cterm`, `csafe`, `cmemsafe`, `cmemcleanup` or `ctermmemsafe`: what an overflowing signed operation
yields, since the task does not state its compiler (default: `Undefined`).

* `["Wraps"]`: the two's-complement value, as gcc and clang define it under `-fwrapv`; **an answer is
  then about the program built with `-fwrapv`** (an optimizing build without it assumes signed
  overflow away). With `Mathematical` integers, `Wraps` reads them as
  `Wrapping`, since the mathematical reading has no wrap-around, and says so on standard error.
* `["Undefined"]`: the execution stops there, SV-COMP's reading, which is also the answer for a build
  that traps on overflow.
* `["Arbitrary_value"]`: any value of the type, every choice covered (both routes; with `Modulo` integers
  the rewriting writes the choices, `--wrap-integers=arbitrary`); a `YES`
  then holds for every build in which an overflowing operation yields some value or ends the program,
  and a `NO` may rest on the values chosen, which a note on standard error says before solving.

A YES for every compiler, optimizing ones included, is overflow-freedom (`-p cnooverflow`, which reads
no reading of overflow) together with `Undefined`. A reading is refused up front where it means
nothing: any of them with unbounded integers, `Wraps` with `Auto` integers (the rewriting's
per-program choice excludes wrapping signed arithmetic).

`-v` turns on the **front-end** diagnostics (parsing, loading) and the banner; solver-internal
tracing is the `verbose` setting inside the configuration, which is what a `dbg_` configuration
sets. Neither implies the other.

## Program verification

### OCaml programs with RCaml

RCaml verifies an OCaml program by refinement type inference, including programs with algebraic effects and
deep handlers and with delimited control (the refinement type system of the POPL 2024 paper on answer refinement
modification, Kawamata, Unno, Sekiyama and Terauchi). Input: a `.ml` file, `-p ml`.

**What its answer means.** RCaml prints one line per assertion, `<verdict>,<iterations>` followed by the
assertion, and the verdict is about the program:

- `valid`: the annotated refinement types are derivable, so the program meets its specification.
- `invalid`: the program is shown to violate its specification. RCaml reports it when the refinement-type
  constraints have no solution **and** that implies a violation, which today means that the constraints are
  complete for the program (every program meeting the specification would have a solution): a first-order program
  over `int`, `bool`, `unit`, tuples, `list`, `option` and the variant types it declares (no records, references,
  exceptions, effects, loops, floats, strings or polymorphism; no function passed, returned, stored in data or
  partially applied); `+ - * / mod ~-` (a zero divisor counts as a failure, since `Division_by_zero` escapes),
  comparisons, `&& || not`, `if`, `match`; no annotation other than `[@@@assert]`, `[@@@property]` or `[@@@chc]`, and
  none mentioning `/` or `mod`; and a safety specification (no temporal effect). For such a program the generated
  constraints encode its runs without abstraction (argued; a proof over the constraint generator's rules is still
  owed), so having no solution means some run fails (or, for `[@@@property]`, some
  tuple of the functions' graphs violates the property). This generalizes the relative completeness of the type
  system for first-order programs (Unno, Terauchi and Kobayashi, POPL 2013). Integers are read as mathematical
  integers.

  Outside that fragment (higher-order functions, effect handlers, references, ...) RCaml reports `invalid` only
  together with a **run of the program that violates the specification**: when the constraints have no solution,
  it executes the program on small inputs (the asserted function's first-order arguments that satisfy their
  refinements, integers in a small range, short lists) under a bound on evaluation steps, and a run that fails an
  `assert`, lets `Division_by_zero`, an exception or an operation the specification does not allow escape, or
  returns a result outside the asserted result refinement makes the answer `invalid`. With
  `"report_counterexample": true` in the RCaml configuration the run is printed after the verdict line:

  ```
  invalid,0   	@assert type_of(main) <: ($x639:int) -> {$v643: int | $v643 = $x639} [#1]
  counterexample (a run of the program): main 0
    outcome: the result is outside the asserted result type
    result: 1
  ```

  The evaluator follows OCaml 5's call-by-value semantics with deep handlers, except that integers are
  mathematical and a continuation may be resumed more than once (the calculus RCaml implements; OCaml would raise
  `Continuation_already_resumed`).
- `unknown`: neither was shown. This includes every other program whose constraints have no solution and for which no failing run was found: **no
  refinement typing exists for the annotation in RCaml's type system**, but the type system is incomplete
  (mutable references are not tracked flow-sensitively, an invariant may need an existential over a list's
  elements, the refinement of a function-typed parameter is shared by every function passed there), so the program
  may still be safe, unless a failing run is found (above). `benchmarks/OCaml/safety/popl24/arm/bfs-SAT.ml` is such a program. With `"verbose": true` in the
  configuration (the `dbg_rcaml*` configs) the reason is printed on stderr (`unsat withheld (...)`). Under a
  configuration that assumes functions cannot fail (`cgen_config` fields `never_fail`, `can_fail_only_at_total_apps`
  or `can_cause_temp_eff_only_at_total_apps`: the `rcaml_*no_fail*`, `rcaml_*no_part*` and `rcaml_temp_eff_*`
  configs) a failed proof is `unknown` too: those options look only for typings of a restricted shape (every
  function argument refined by `true`, for instance).
- `timeout`: the configured time limit was reached.

CoAR before version 4.1, and the archived artifacts of the POPL 2024 and POPL 2027 papers built from it, printed
`sat` for `valid` and `unsat` for "no refinement typing exists" (not `invalid`); the `artifacts/popl24ae/` and `artifacts/popl27ae/`
directories here build the current source and print `valid`/`invalid`. Optimization problems (`[@@@infer]`) print OptPCSat's answers.

#### Safety verification

With PCSat:

```bash
./_build/default/main.exe -c ./config/solver/dbg_rcaml.json -p ml ./benchmarks/OCaml/safety/simple/sum.ml
```

With GSpacer:

```bash
./_build/default/main.exe -c ./config/solver/dbg_rcaml_wopp_gspacer.json -p ml ./benchmarks/OCaml/safety/simple/sum.ml
```

With Spacer:

```bash
./_build/default/main.exe -c ./config/solver/dbg_rcaml_wopp_spacer.json -p ml ./benchmarks/OCaml/safety/simple/sum.ml
```

Other configurations choose how the constraints are generated or who solves them. A predicate-polymorphic definition
is checked once per use by default (copying its constraints); `rcaml_ppuniv.json` checks it once, its functional
parameters' predicates becoming universally quantified functions (a QpCSP), and `rcaml_ppfu.json` extends that to
the refinements of its first-order arguments. `rcaml_ghost.json` inserts a ghost integer parameter before every
function-typed parameter, with which the type system is relatively complete (Unno, Terauchi and Kobayashi, POPL 2013).
`rcaml_adt_inv*.json` give each constructor a refinement template that every construction establishes and every match
assumes, and `rcaml_pp.json` makes constructors and reference types predicate-polymorphic. `rcaml_hoice.json`
and `rcaml_mucyc_unwind_interp.json` solve with HoIce and MuCyc, and `rcaml_printer.json` prints the generated constraints, preprocessed,
as SMT-LIB2 instead of solving them.

```bash
./_build/default/main.exe -c ./config/solver/rcaml_ppuniv.json -p ml ./benchmarks/OCaml/safety/pred_poly/app_one_instance_valid.ml
# valid,...
```

#### Temporal verification

The temporal effects of recursive functions are least and greatest fixpoint predicates. With
`rcaml_temp_eff_muval.json` the generated constraints become a fixpoint-logic validity problem, which MuVal solves.
A proof is answered `valid`. A refutation is answered `unknown`: a termination or temporal specification is
violated only by an infinite run, which a refutation of the constraints does not exhibit (and traces, their
concatenation and regular-expression membership are uninterpreted for the solver). A problem whose shape the translation cannot
take is printed and answered `unknown`, as `rcaml_temp_eff.json` answers every temporal problem.

```bash
./_build/default/main.exe -c ./config/solver/rcaml_temp_eff_muval.json -p ml ./benchmarks/OCaml/temporal/simple/recursive_callee_terminates_valid.ml
```

#### Relational verification

A relational property of the program's functions, proved by MuCyc's relational proof search with lemmas, is under
[OCaml programs, by induction with lemmas](#ocaml-programs-by-induction-with-lemmas).

### OCaml programs with EffCaml

EffCaml verifies an effectful OCaml program by higher-order model checking. Input: a `.ml` file,
`-p ml`. The program's specification is an alternating tree automaton (`[@@@check_toplevel "..."]`), and the
model checker is the one EffCaml's `solver` field names:

- `effcaml.json` checks with HorSat2, which reads the alternating automaton as it is (several rules for one state
  and terminal joined into one disjunction); build `horsat2` and place it in the current directory.
- `effcaml_trecs.json` checks with TRecS, which takes only a deterministic trivial automaton: each transition's
  disjuncts become trivial transitions, and a specification is checked only when that gives one transition per
  state and terminal; otherwise (a disjunction, as an `if` or a boolean operator's specification usually has) the
  problem is refused with the state and terminal named, as is a disjunct that puts two states on one child (every
  annotated program under `benchmarks/OCaml` is refused so, at `q0 if`). Build `trecs` and place it in the current
  directory.

```bash
./_build/default/main.exe -c ./config/solver/dbg_effcaml.json -p ml ./benchmarks/OCaml/temporal/oopsla24/mutable_set_not_b_false_UNSAT.ml
./_build/default/main.exe -c ./config/solver/effcaml.json -p ml ./benchmarks/OCaml/temporal/oopsla24/file_SAT.ml
# sat
```

### Tree-processing programs with EffCaml

EffCaml also verifies tree-processing programs written as extended higher-order multi-parameter tree transducers
(EHMTT): a program over input and output trees, with a tree automaton and a type for each function stating which
trees it may receive and must return (the method of the APLAS 2010 and POPL 2010 papers in the references). Input: a `.hmtt` or `.ehmtt` file, `-p homc`, with EffCaml's configuration.
The program is reduced to higher-order model checking problems with a trivial tree automaton, checked by the model
checker EffCaml's `solver` field names: HorSat2 under `effcaml.json`, after each problem is translated into the
equivalent one with an alternating automaton and without finite data, and TRecS under `effcaml_trecs.json`, which
reads the problems as they are; build `horsat2` (or `trecs`) and place it in the current directory. The
reduction is EffCaml's alone: TRecS's and HorSat2's own configurations decide HORS problems and refuse an EHMTT,
naming the EffCaml configuration that uses that checker. EffCaml also takes a `.hrs`/`.hors` HORS problem and
hands it to the checker its `solver` names, as [below](#higher-order-model-checking).

```bash
./_build/default/main.exe -c ./config/solver/effcaml.json -p homc ./benchmarks/EHMTT/aplas2010/isort_sat.hmtt
# sat
```

An EHMTT is reduced to several HORS problems: `main` (the whole program) and one `coerceN` per coercion; it is
`sat` when every one is satisfied. This proves the output safety property, without guaranteeing eventual
output. The reduction is sound but incomplete: a rejected HORS problem can be a false alarm, for example when
repeated inspections of one input tree lose their correlation (see the APLAS 2010 and POPL 2010 references). So a
rejection is answered `unsat` only when the reduction is complete for the program (syntactically linear, no
coercion, no `gen`, a deterministic output automaton) or when running the program on concrete inputs confirms the
violation; otherwise the answer is `unknown`, and the checker's counterexample goes to standard error marked as
possibly spurious.
The input file name `-` reads standard input, which is always taken to be an
EHMTT (`cat f.hmtt | ./_build/default/main.exe -c ./config/solver/effcaml.json -p homc -`). Two fields of `ehmtt`
in the EffCaml config, read whichever checker its `solver` names, change what a run does besides the verdict:

```json
[ "EffCaml", { "ehmtt": { "check_all_problems": true, "hors_dir": "out" } } ]
```

A `sat` answer holds for every program. The reduction is complete only for a linear program (no input tree
case-analyzed twice, a copy being a case analysis) without coercions and with a deterministic output automaton
(the POPL 2010 paper's Theorem 4.3), so a refutation is answered `unsat` only when the tool can establish that
(by a syntactic sufficient condition for linearity). Otherwise the tool runs the program, under the papers'
call-by-name semantics, on the input trees the input automaton accepts, smallest first and up to fixed bounds: when
some output is rejected, or a coercion is applied to a tree outside its language, the answer is `unsat` and stderr
names the inputs and the violation; when the search finds nothing, or cannot run the program (a `gen`, or a main type
with a function-typed parameter), the answer is `unknown`, and the checker's counterexample is printed on stderr
marked as possibly spurious.

`check_all_problems` (default `false`: stop at the first problem not satisfied) checks every problem and reports
each one's outcome, with the checker's counterexample, on stderr; the verdict on stdout is the same either way.
`hors_dir` (default none) writes every generated problem into that directory as `main.hors`, `coerce1.hors`, ...,
in TRecS's dialect, before any translation for HorSat2.
With `verbose` set, the reduction's statistics (order, sizes, rule and state counts, times) go to stderr.

#### XML types as tree automata

Input: a `.xt` file, `-p xmltype`, with the printer configuration; nothing is solved. The file is a sequence
of regular tree expression type definitions (EffCaml's XML-type front end), the first of
which is the start type: an upper-case name is a type, `label[...]` an element with its content, `,`
a sequence, `|` a choice, `*` and `?` repetition and option, `()` the empty sequence.

```
type Xhtml  = html[head[meta[]*,title[],meta[]*],body[Blocks]]
type Blocks = (h1[]|p[]|div[Blocks])*
```

Stars and options are eliminated and the result is printed as a trivial tree automaton accepting the trees of
the start type in the binary first-child/next-sibling encoding (`leaf` ends a sequence; `q0` is the initial
state), in the `%BEGINA` syntax that `.hors` and `.hmtt` files use, so it can be pasted into one as its input or
output automaton:

```bash
./_build/default/main.exe -c ./config/solver/printer.json -p xmltype ./benchmarks/EHMTT/xmltype/xhtmlmini.xt
# %BEGINA
# q0 html -> q4 q3.
# q1 leaf -> .
# ...
# %ENDA
```

A syntax error is reported as `error: <file>:<line>:<column>: ...` with status 1, as are an empty file, a type
defined twice and a reference to an undefined type.

An `.hmtt` file can take such type definitions directly, in a `%BEGINX ... %ENDX` section in place of its
`%BEGINA ... %ENDA` section; the type names are then the automaton's states, so the `%BEGINT` specification and
`coerce` (and `gen`) name types:

```
%BEGING
S x -> Appendix (coerce Doc (F x (a leaf leaf))) leaf.
...
%ENDG

%BEGINX
type Doc    = doc[Preface, (Div|P|Note)*]
...
type Xhtml  = html[head[meta[]*,title[],meta[]*],body[Blocks]]
type Blocks = (h1[]|h2[]|h3[]|h4[]|h5[]|h6[]|h7[]|h8[]|h9[]|p[]|b[]|div[Blocks])*
%ENDX

%BEGINT
S : Doc -> Xhtml.
%ENDT
```

The section is read when the file is (`/* */` and `(* *)` comments both work in it; a `%ENDX` inside a `(* *)`
comment ends it), and its syntax errors give the `.hmtt` file's own line and column. The automaton checked is what `-p xmltype`
prints for the definitions, with a state for every type: definitions that refer to one another form one schema,
each schema is translated separately (as if each were its own `.xt` file), and the schemas' automata are put side by
side. The model checkers see the state of type `T` as `qT`, since their automaton syntax reads a capitalized name as
a non-terminal. A file with both a `%BEGINA` and a `%BEGINX` section, a type name that the section does not define,
and a type name in a file with a `%BEGINA` section are refused with a message naming the file. Only automata in the
first-child/next-sibling encoding can be written this way: an input whose symbols are unary (`a*b*e` over `a -> q.`)
or nullary other than `leaf` (`qBool true -> .`) keeps its `%BEGINA` section.

```bash
./_build/default/main.exe -c ./config/solver/effcaml.json -p homc ./benchmarks/EHMTT/xmltype/gapid_html_xml_types_nonlinear_sat.hmtt
# sat
```

### C programs

A C program and a temporal property are reduced to fixpoint logic validity and checked by MuVal.
Input: a `.c` file, `-p cltl` (LTL) or `-p cctl` (CTL).

#### LTL verification

Build `ltl3ba` and place it in the current directory.

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval.json -p cltl ./benchmarks/C/ltl/cav2015ltl/coolant/coolant_basis_1_safe_sfty.c
```

The benchmark set of [Ultimate LTL Automizer](https://github.com/ultimate-pa/ultimate/tree/dev/trunk/examples/LTL)
(the CAV 2015 evaluation) is not shipped; `script/fetch_benchmarks.sh cav2015ltl` places it under
`benchmarks/C/ltl/cav2015ltl` from a pinned commit of the Ultimate repository.

The configuration's `frontend.c_wide_nondets` set to `["Width_bounded"]` bounds 32-/64-bit
`__VERIFIER_nondet_*` results by their width. By default an unsigned draw is only constrained by
`x >= 0` and a signed one is unbounded, because the width bounds cost solver time and rarely decide
anything; a property that depends on the upper bound of an `int` or `uint` needs it.

#### CTL verification

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval.json -p cctl ./benchmarks/C/ctl/pldi2013ctl/industrial/1-acqrel-AGimpAF-succeed.c
```

Please obtain and use the benchmark set from the following paper:
* Byron Cook and Eric Koskinen. Reasoning about nondeterminism in programs. PLDI 2013.

#### Which temporal semantics

Tools that check temporal properties of programs answer differently on the same input, because they read a
program's runs differently. Each such choice is a field of MuVal's `temporal_semantics` configuration member, read
with `-p cltl` and `-p cctl` and, where the field applies, with `-p ltsbuchi`, `ltsexbuchi` and `ltsmucal`; a mode that
cannot state a value refuses it with a message naming the field.

| field | values (default first) | meaning |
| --- | --- | --- |
| `names` | `Globals_and_main_outer_locals`, `Globals` | the variables an atom of a C LTL property may name: also a local of `main`'s outermost block, or file-scope variables only |
| `atom_read` | `Before_step`, `After_step` | a run's i-th letter is the state before its i-th step, or after it (the start state is then never read) |
| `initial` | `Leading_assignments_folded`, `Main_entry` | a C run starts after `main`'s leading straight-line assignments, draws and assumptions, or at `main`'s entry |
| `terminating` | `Stutter`, `No_run`, `Final_state_false` | after a final state the state repeats forever; nothing follows and the path is not a run; or the state has no successor and every modality is false there (CTL and mu-calculus only) |
| `abort_exit` | `As_terminating`, `Abort_no_run` | `abort()`, `__VERIFIER_error()` and `__assert_fail` end the run as a return from `main` does, or cut the path as `assume(0)` does |
| `blocked` | each mode's own, `No_run`, `Stutter` | after a state whose steps are all disabled: nothing, or the state repeats forever |
| `initial_quantifier` | `Every_initial_state`, `Some_initial_state` | the property must hold of every initial state, or of one |
| `initial_location` | `Start`, `Start_targets` | a T2 program's property is first read at its `START` location, or after one step, as T2 places its checks |
| `rejected_input` | `As_written`, `Error_no_run` | an event-condition-action program (the RERS 2012 convention) continues after an input its `calculate_output` rejects, or that step is an error that cuts the path |

`config/solver/muval_tl_*.json` set one field each, `muval_ultimate_ltl.json` reads C LTL as Ultimate LTL Automizer
does and `muval_t2_ctl.json` reads T2 CTL as T2 does. The example is `AF (x = 1)` on a program that stops with `x = 0`:

```bash
./_build/default/main.exe -c ./config/solver/muval.json -p ltsmucal ./benchmarks/LTS/mucal/dead_end_af_stutter_invalid_no_run_valid.mucal
# invalid
./_build/default/main.exe -c ./config/solver/muval_tl_terminating_no_run.json -p ltsmucal ./benchmarks/LTS/mucal/dead_end_af_stutter_invalid_no_run_valid.mucal
# valid
```

### C programs and LLVM IR

Safety (no call of `reach_error` is reachable) and termination of a C program, in the form the
software-verification (SV-COMP) and termination (termCOMP) competitions pose them, are checked by
compiling the program to LLVM IR and turning that into a problem MuVal solves. There are three
routes from LLVM IR to MuVal, and the C front end of [C programs](#c-programs) is a fourth route
from C that does not go through LLVM. The whole of the first two, from the C program on, also
runs inside CoAR as one command ([Athena inside CoAR](#athena-inside-coar--p-cterm--p-csafe)):

| route | entry | from LLVM IR to MuVal | external tools | LLVM 19 bindings in CoAR | status |
| --- | --- | --- | --- | --- | --- |
| direct | `-p llvmsafe`, `-p llvmterm` (for bit-vectors with a `frontend.llvmfront` file whose `integers` is `Bit_vector`, e.g. `config/llvmfront/bv.json`) on a `.ll` or `.bc` file; `--frontend=direct` of the competition scripts | CoAR reads the IR itself and builds a muCLP problem | clang 19 | **needed** | the termCOMP script's route for its categories `C`, `C_Mod` and `C_BV`; in the SV-COMP scripts selected with `--frontend=direct` |
| llvm2lts | `--frontend=llvm2lts` of the competition scripts | the separate program `llvm2lts` writes a T2 transition system, which CoAR reads with `-p ltssafe` or `ltsterm` (for `bv`, under a configuration whose `t2_integers` is `Bit_vector`) | clang 19, `llvm2lts` | not needed | the SV-COMP script's default for termination and unreach-call in its category `C`; the default of the `solver_llvm2lts.sh` scripts |
| llvm2kittel | `--frontend=llvm2kittel` of the SV-COMP script | `llvm2kittel` writes a T2 transition system, read as above | clang and `opt` of LLVM 3.6.2, `llvm2kittel` | not needed | the SV-COMP script's default for every other task; the termCOMP script's `C_assume` and memory-safety categories |
| C front end | `-p cltl`, `-p cctl` on a `.c` file | no LLVM IR: the C program is read directly into muCLP | `ltl3ba` for `cltl` | not needed | LTL and CTL properties only ([C programs](#c-programs)) |

`llvm2lts` is a program of its own for the scripts: its source is in `lib/llvm2lts`,
`script/llvm2lts/dune.sh` builds it, and CoAR sees only the T2 file it writes. A CoAR built with the
LLVM 19 OCaml bindings also has it inside, for Athena's route below.
The **direct route** is the termCOMP script's route for its categories `C`, `C_Mod` and `C_BV`, and the
SV-COMP script takes it when asked (`--frontend=direct`); it is the only route that needs CoAR to be built with the
LLVM 19 OCaml bindings (see [External tools](#external-tools-optional)).

Before compiling, the competition scripts rewrite the C program into C whose pointers and heap
blocks are arrays (Ptr2Arr). There are two such C-to-C steps, chosen with `--ptr2arr`: `old`, the
original tool (`script/llvm2kittel_route/Ptr2Arr`; for modular integers followed by `script/llvm2kittel_route/SemanticAugmentor`, and on
the llvm2kittel route for bit-vectors `script/llvm2kittel_route/TypeAnnotator` annotates the T2 file with types), and
`fc`, a rewrite built on Frama-C (`lib/Ptr2ArrFC`), the default of the llvm2lts and direct
routes.

#### The direct route

`-p llvmterm` checks termination of `main` and `-p llvmsafe` that no call of `reach_error` (or
`__VERIFIER_error`) is reachable; the answer is `YES` (the property holds), `NO` (it does not) or
`MAYBE`. An input with a construct the translation does not support is answered `MAYBE`, with the
reason on standard error. The IR must come from clang 19 **with debug information** (`-g`; a module
without it is refused). The scripts compile at `-O0` with clang's `optnone` marking switched off,
so that the frontend's own passes may run, and with `-fno-finite-loops`, so that a loop without side
effects is not assumed to terminate:

```bash
clang-19 -S -emit-llvm -g -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off \
  ./benchmarks/C/termination/termcomp2026/non-guard_partition.c -o /tmp/non-guard_partition.ll
./_build/default/main.exe -c ./config/solver/muval_yesno.json -p llvmterm /tmp/non-guard_partition.ll
# YES
```

Integers are read as mathematical integers by default; a solver configuration whose
`frontend.llvmfront` is `./config/llvmfront/modulo.json` (`config/solver/muval_yesno_llvmfront_modulo.json`)
reads them modulo 2^N, `termcomp.json` reads every integer as a member of Z, as termCOMP reads C (no
conversion into a type's range except of an unsigned constant spelled by its signed pattern, a
`__VERIFIER_nondet_*` value in its type's range, a declared-only function as changing nothing, and a declared-only
`__VERIFIER_assume(0)` as `exit(0)`; `termcomp_unconstrained.json` the same with nondeterministic values unbounded),
and a `frontend.llvmfront` of `./config/llvmfront/bv.json` (the field `integers` at `Bit_vector`) reads every value as a bit-vector of its
width. A program that uses pointers or the heap should go through a Ptr2Arr step first, as the
scripts below do.

`-p llvmconc` takes the IR of a program that creates threads and answers one line per obligation, `name: YES|NO|MAYBE`,
each as soon as it is decided: `deadlock` (no global deadlock is reachable), and for each
thread (`main`, or `t<k>:<start function>`) `fin[...]` (it does not run forever) and `nodead[...]` (it does not stop
before its end), then `term[...]` for a thread's termination, the two together. Termination is without fairness, and
the end of the process ends every thread. A program that creates no thread is answered `MAYBE` (`-p llvmterm` asks
its termination). `benchmarks/C/concurrency/` has the inputs, and its `obligations.txt` the expected answer of each
obligation; the `.ll` files are compiled from the `.c` sources by `script/fetch_benchmarks.sh c-concurrency-ll` (Docker, a pinned
clang 19 image).

#### Athena inside CoAR (`-p cterm`, `-p csafe`)

An Athena configuration (`config/solver/athena*.json`) runs the scripts' route from a C program to a
verdict in one command: the Frama-C rewriting (`lib/Ptr2ArrFC`), clang 19, llvm2lts or the direct
translation, then MuVal. `-p cterm` checks termination and `-p csafe` unreach-call safety; the
answer is `YES`, `NO` or `MAYBE` (with the reason on standard error when a step declines the
program), and `--c-data-model ILP32` reads a program of the 32-bit data model (default LP64):

```bash
./_build/default/main.exe -c ./config/solver/athena.json -p cterm ./benchmarks/C/termination/termcomp2026/non-guard_partition.c
```

Which configuration to give is the subject of [Athena modes](#athena-modes) below. A
configuration also names clang (`clang`, default `clang-19` on the `PATH`; it also preprocesses a `.c` input
unless `preprocessor` is `Gcc`, so clang is the only compiler the route runs), the MuVal configuration
(`solver`) and where to keep the intermediate files (`work_dir`; by default they are removed). The
rewriting needs CoAR to be built with Frama-C 33 (opam `frama-c`), and the translations with the LLVM
19 OCaml bindings; a CoAR built without one refuses the route, naming what is missing. `-p cltl` and
`-p cctl` keep reading C with the C front end, a different method: the same program can get two
correct, different answers, since Athena reads C's integers with their width.

Further problem classes use checks of the rewriting. `-p cnooverflow` asks whether a signed
operation can overflow, `-p cmemcleanup` whether every allocated block is freed (valid-memcleanup), and `-p cnodatarace`
whether two threads can access one location at once, one writing and one access not atomic (no-data-race). `-p cmemsafe` asks whether a
memory-safety violation (an invalid dereference or free, and a leak as `memtrack` says) is
reachable. `-p ctermmemsafe` asks termination of a program without such a violation, as termCOMP's
`C_MemorySafety` category does: termination with every violation ending the execution, and memory
safety, are solved side by side by two runs of CoAR; the answer is the termination answer, or
`UNSAFE` when a violation is reachable (on the direct route the two runs are `-p llvmterm` and `-p llvmsafe`). Further fields select termCOMP's
reading of C (`"integers": ["Unbounded"]`: mathematical integers, a nondeterministic value in its
type's range), the rewriting's unbounded regions, llvm2lts's hoisting and the assumption of memory safety for
`-p cterm`; `script/termcomp/solver_llvm2lts.sh` and `script/svcomp/helpers/solver_llvm2lts.sh` write
such a configuration for each task.

#### Athena modes

A mode is a configuration file under `config/solver/`, given with `-c`; every mode takes every C problem above
(`-p cterm`, `csafe`, `cmemsafe`, `cnooverflow`, `cmemcleanup`, `cnodatarace`, `ctermmemsafe`) unless its entry says
otherwise. The modes differ in two things: how the program's integers (and the other choices C leaves open) are read,
which decides the correct answer, and which translation of the LLVM IR is taken, which decides only how the answer is
found. The same program can have different correct answers under two readings, so choose the reading first.

**Readings of C** (the direct translation of the LLVM IR to muCLP, the default route):

| mode | configuration | what it reads | use it when |
| --- | --- | --- | --- |
| Default | `athena.json` (the code's defaults) | C's own reading of machine integers (`integers` `Wrapping`, `signed_overflow` `Undefined`): unsigned arithmetic and the narrowing and sign-changing conversions wrap modulo 2^N, so `UINT_MAX + 1u == 0u` holds, and a signed overflow is undefined and ends the execution (a `YES` holds for every compiler), on either `route`; a nondeterministic value is one of its type's; a function the program only declares changes nothing and returns a value of its type; `__VERIFIER_assume(0)` loops forever. On the direct route values are held as the mathematical reading holds them and only arithmetic no overflow flag keeps in range is reduced (`direct_wrap_reduction` `Unguarded_only`), which means the same as reducing every value. `athena_svcomp.json` reads integers the same way and differs in the other choices: a program with bit operations on variables is read again as bit-vectors (`bv_fallback`), a declared-only function is declined, and the rewriting's regions are unbounded | a C program that belongs to no competition or paper, read as C |
| Modulo Arithmetic | `athena_mod.json` | integers reduced modulo 2^N wherever they can leave their type's range, signed arithmetic wrapping as under gcc's `-fwrapv` (`signed_overflow` `Wraps`) | the program's behavior depends on wrap-around and its bit operations have a constant operand; the Modulo Arithmetic mode of the Athena paper (FSE 2026), e.g. on Shi et al.'s FSE 2022 programs |
| Bit-Vector | `athena_bv.json` | every value as a bit-vector of its width, signed arithmetic wrapping (`Wraps`) | the program uses bit operations on two variables or shifts by a variable amount, which only bit-vectors translate; the Bit-Vector mode of the Athena paper |
| Auto | `athena_auto.json` | chosen per program by the rewriting: bit-vectors where a bit operation needs them, otherwise mathematical integers with a reduction modulo 2^N wherever Frama-C's value analysis (Eva; `eva_timeout_s`, `eva_precision`) cannot show that a value stays in its type's range; a signed overflow ends the execution (`Wraps` is refused) | a program of unknown origin with machine integers, when neither of the two above is known to fit |
| termCOMP | `athena_termcomp.json` | termCOMP's reading of C: unbounded mathematical integers (no over- or underflow), a nondeterministic value in its type's range, a declared-only function terminating without side effects, `__VERIFIER_assume(0)` as `exit(0)`; the rewriting's regions unbounded | termCOMP's category "Termination of C" and corpora that assume mathematical integers; the Athena paper's mode None |
| termCOMP, unconstrained | `athena_termcomp_unconstrained.json` | as termCOMP, except that a nondeterministic value may be any integer, outside its type's range too | reproducing a tool that reads termCOMP's programs with unbounded nondeterministic values, unlike termCOMP's rules, which give a value of its C type's range: the Athena artifact's mathematical-integer mode, or Ultimate Automizer with "Assume nondeterminstic values are in range" off |
| termCOMP through the LLVM frontend | `athena_termcomp_llvmfront.json` | termCOMP's reading stated in the LLVM frontend's own file (`config/llvmfront/termcomp.json`) rather than in the Athena fields, with the older solver configuration `muval_yesno_direct.json` | reproducing results taken with it; `athena_termcomp.json` is the entry for termCOMP's reading otherwise |
| SV-COMP | `athena_svcomp.json` | SV-COMP's reading: machine integers (unsigned arithmetic and narrowing conversions wrap, a signed overflow is undefined and ends the execution), a program with bit operations on variables read again as bit-vectors (`bv_fallback`), a declared-only function declined, `__VERIFIER_assume(0)` looping forever; the rewriting's regions unbounded | an SV-COMP task run by hand with this file, passing the task's data model (ILP32 or LP64, from its `.yml`) with `--c-data-model` (default LP64). The competition scripts do not read this file: `script/svcomp/helpers/solver.sh` writes its own `<task>_athena.json` per task, and `solver_llvm2lts.sh` its own `athena.json` |
| Three-valued undefined behavior | `athena_direct_three_valued.json` | machine integers as SV-COMP reads them, each question solved twice, once with undefined behavior read as anything at all and once as ending the execution, and the two answers combined: `YES` (holds however the program is compiled), `NO` (fails on an execution free of undefined behavior), `UB-DEPENDENT` (holds when every undefined operation traps, fails under some compilation that exploits one) or `MAYBE` | `-p cterm` and `-p csafe` only: asking whether a verdict depends on how a compiler treats undefined behavior |
| Three-valued, with forward progress | `athena_direct_three_valued_progress.json` | as above, with C11 6.8.5p6 read: a loop with a non-constant condition that diverges with no observable event is undefined behavior (clang runs without `-fno-finite-loops`) | as above, for a compiler that assumes such loops end, as optimizing clang and gcc builds do |

For example, a recursive function negating a nondeterministic `int` terminates when the negation of `INT_MIN` stops
the execution and recurses for ever when it wraps:

```bash
./_build/default/main.exe -c ./config/solver/athena_direct_three_valued.json -p cterm ./benchmarks/C/termination/simple/recursive_negation_at_int_min_true-termination.c
# UB-DEPENDENT
```

**The llvm2lts route** (`athena_llvm2lts.json`, `athena_llvm2lts_mod.json`, `athena_llvm2lts_bv.json`,
`athena_llvm2lts_auto.json`): the Default, Modulo Arithmetic, Bit-Vector and Auto readings above, with the LLVM IR
translated by llvm2lts to a T2 transition system instead. Use it to reproduce the
competition scripts' llvm2lts route, or for a program the direct translation declines (the reason is on standard
error). Only this route reads `hoist`, `tail_recursion` and `control_flow`; it does not take `signed_overflow`
`Arbitrary_value`, `undefined_behaviour` `Is_violation` or the three-valued reading.

**A reading not listed** is a configuration file stating the fields that differ from the defaults, e.g.
`["Athena", { "integers": ["Bit_vector"], "signed_overflow": ["Undefined"] }]`. The fields of the C reading are the
table of the next section; the others are those of `lib/Athena/config.ml`, each with its default and its meaning:
`route` (`Direct`, `Llvm2lts`), `signed_overflow` (below, under [Frontend choices](#frontend-choices-in-the-configuration)),
`undefined_behaviour` (`Path_stops`, `Is_violation`, `Three_valued`), `progress_rule`, `bv_fallback`, `regions`,
`allocation_counter`, `floats`, `wrap_form` (the llvm2lts route: how a reduction into a type's range is written, `Wrap_cases`,
the identity where the value is already in range, at most three cases where its bounds lie within one period of the range,
and a remainder formula elsewhere, or `Wrap_modulo`, the remainder
formula everywhere; the two mean the same), `direct_wrap_reduction` (the direct route's: `Unguarded_only` by default (under `Wrapping` with
`Undefined`, reduce only arithmetic no overflow flag keeps in range and hold every other value as the mathematical
reading does; under any other reading the frontend file's own form), `One_period` (a choice between linear terms
where an interval allows), or `Remainder` (the frontend file's own form, the remainder unless the file says
otherwise); all mean the same), `memory`, `memtrack` and the memory-safety fields, and `witness` (the direct route:
after a `YES`, print the invariant of each loop head, for a correctness witness).

#### Which semantics: C as each competition, paper and tool reads it

A C program does not fix its own meaning: whether integers wrap, what range a nondeterministic value has, what a
function the program declares but does not define does, and what `__VERIFIER_assume(0)` does are choices each
competition, benchmark collection and tool makes for itself, and one program can have different correct answers
under two of them. CoAR offers each choice as a configuration field, so a program can be checked under the semantics
of the source it comes from. The fields:

| field | values (default first) | meaning |
| --- | --- | --- |
| `integers` | `Mathematical`, `Unbounded`, `Modulo`, `Bit_vector`, `Wrap_unsigned`, `Wrapping`, `Auto` | mathematical integers bounded by their type (no wrap-around); mathematical integers with no bound (no over- or underflow); integers reduced modulo 2^N; bit-vectors; C's machine integers (unsigned arithmetic wraps, a signed overflow is undefined); machine integers with a signed overflow as `signed_overflow` says; chosen per program by the rewriting (bit-vectors where a bit operation needs them, else mathematical integers reduced modulo 2^N wherever a value may leave its type's range) |
| `signed_overflow` | `Undefined`, `Wraps`, `Arbitrary_value` | what an overflowing signed operation does: undefined behavior (the execution stops), two's-complement wrap-around (gcc's `-fwrapv`), any value of the type |
| `nondet_range` | `Type_range`, `Unconstrained` | under `Unbounded` integers: a nondeterministic value (a `__VERIFIER_nondet_T`, a declared-only function's result) is a value of its C type's range, or any integer |
| `external_calls` | `External_no_effect`, `External_havoc`, `External_refused` | a function the program declares and does not define: it changes nothing and returns a value of its return type; it may also write every global object and every object reachable through a pointer; the program is declined. Each function read so is named on standard error as an assumption |
| `external_return` | `Returns`, `May_not_return` | such a function returns; or it may also never return, so that termination fails wherever it is called |
| `assume` | `Assume_loops`, `Assume_exits` | a declared-only `__VERIFIER_assume(c)` with `c` false loops forever (an infinite execution), or ends the execution as `exit(0)` does. A program's own definition of the function is always its meaning |

The semantics of each source, with the configuration that selects it (`-c config/solver/<file>`) and an example run
on a file of the corpus (`benchmarks/upstream/` holds the competitions' and papers' collections as submodules):

| source | its rules | configuration | the fields it sets | example |
| --- | --- | --- | --- | --- |
| termCOMP, category "Termination of C" (rules: https://github.com/TermCOMP/termcomp-reference, `c.tex`) | mathematical integers ("over- or underflows cannot occur"); a declared-only function is "terminating, ha[s] no side effects, and return[s] a non-deterministic value according to the function's return type"; `int` 32 bits, `long` 64 bits (unsigned types are not listed and are taken at the width of the signed ones); a program with undefined behavior has no correct answer but MAYBE; termCOMP's collection defines `__VERIFIER_assume` as `exit(0)` where the assumption fails (TPDB pull request 54) | `athena_termcomp.json` (`script/termcomp/solver.sh` and `solver_llvm2lts.sh` for the competition's categories) | `Unbounded`, `Type_range`, `External_no_effect`, `Returns`, `Assume_exits` | `-p cterm` on `term-comp/C/Ultimate/NonTermination2_false-termination.c`: `YES` (the doubling loop cannot pass `INT_MAX`, so it stops) |
| termCOMP as some tools read it (nondeterministic values unbounded) | as above, but a nondeterministic value is any integer | `athena_termcomp_unconstrained.json` | as above with `Unconstrained` | the same file: `NO` (the file's name gives this answer) |
| SV-COMP, termination (rules: https://sv-comp.sosy-lab.org/2026/rules.php) | GNU C with the task's data model (ILP32 or LP64) and machine integers; `__VERIFIER_nondet_X` returns "an arbitrary value of the indicated type"; "all non-standard functions are defined"; `__VERIFIER_assume(0)` "loops forever"; termination is `LTL(F end)`, and a counterexample is an infinite execution | `athena_svcomp.json` by hand; the competition scripts (`script/svcomp/helpers/solver.sh`, `solver_llvm2lts.sh`) do not read it but write an Athena configuration per task that states SV-COMP's choices field by field (signed overflow `Undefined`, `External_refused`, `Assume_loops`), the integers chosen by the category or `--integers` | `Wrap_unsigned` (signed overflow undefined), bit operations on variables read as bit-vectors (`bv_fallback`), `External_refused`, `Assume_loops`; `--c-data-model` from the task | `-p cterm` on `sv-comp/c/termination-bwb/and-04-false.c` (bit operations on variables, read as bit-vectors): `NO` |
| SV-COMP, no-overflow (`LTL(G ! overflow)`) | as above; a signed overflow is the violation | `athena_svcomp.json` with `-p cnooverflow` | as above | `-p cnooverflow` on `benchmarks/C/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.c`: `NO` (an overflow is reachable) |
| SV-COMP, unreach-call (`LTL(G ! call(reach_error()))`) | as above | `athena_svcomp.json` with `-p csafe` | as above | -- |
| Shi et al., FSE 2022 benchmarks (https://github.com/FSE2022benchmarks/-FSE-2022-Termination) | real C programs; a name ending `_NT` marks a program that does not terminate as built, its behavior depending on finite-width arithmetic (signed arithmetic wrapping, as built with gcc) | `athena_mod.json` or `athena_bv.json` | `Modulo` or `Bit_vector` with `Wraps` | `-p cterm` with `athena_bv.json` on `fse2022-termination/benchmark/loop/Unsigned_Wraparound_Error_1_NT.c`: `NO` |
| Athena, FSE 2026 (Fathi, Unno, Terauchi, Purandare), its three modes | Bit-Vector and Modulo Arithmetic: the program's finite-width arithmetic; None: "mathematical integer semantics, for example, in benchmarks like TermCOMP that assume this semantics" | `athena_bv.json`, `athena_mod.json`; None: `athena_termcomp.json` | as the rows above | None on the FSE 2022 file above: `YES` (without wrap-around the loop ends) |
| Ultimate Automizer | its CACSL2BoogieTranslator settings choose the semantics (table below) | -- | -- | -- |
| plain C, no competition | C's machine integers (unsigned arithmetic wraps, a signed overflow is undefined); a declared-only function terminates, changes nothing and returns a value of its type | `athena.json` (the defaults) | the defaults | `-p cterm` on `benchmarks/C/termination/termcomp2026/non-guard_partition.c`: `YES` |

To compare with Ultimate Automizer, run it under the semantics of the corpus. Its CACSL2BoogieTranslator settings:

| setting | termCOMP C | SV-COMP |
| --- | --- | --- |
| "Assume nondeterminstic values are in range" | true | true |
| "Use bitvectors instead of ints" | false | the shipped SV-COMP settings |
| "Check absence of signed integer overflows" | IGNORE | the shipped SV-COMP settings |
| "Behavior of calls to undefined functions" | NON_DETERMINISTIC_RETURN | not needed: every non-standard function is defined |

termCOMP's programs that call `__VERIFIER_assume` define it themselves, so no setting for it is needed there.

#### The competition scripts

`script/svcomp/helpers/solver.sh` (SV-COMP) and `script/termcomp/solver.sh` (termCOMP) run a whole
route from a C file. They expect the layout of the competition image (`script/svcomp/Dockerfile`,
`script/termcomp/Dockerfile`), where every tool above is installed, so they are run inside it, for
example as

```bash
solver --property unreach-call.prp --data-model=ILP32 task.c
solver --property termination.prp --frontend=direct task.c
```

The SV-COMP script reads the property from the `.prp` file, takes `--category=C|C_Mod|C_BV`
(mathematical, modular or bit-vector integers), `--frontend=llvm2kittel|llvm2lts|direct`,
`--ptr2arr=old|fc` and `--data-model=ILP32|LP64`, and answers `YES`, `NO` or `MAYBE`.
`script/svcomp/helpers/solver_llvm2lts.sh` and `script/termcomp/solver_llvm2lts.sh` run the llvm2lts
route on its own (the SV-COMP one, with `--frontend=direct`, the direct route); the SV-COMP one also covers
`no-overflow`, `valid-memsafety` and `valid-memcleanup`, and answers in SV-COMP's terms (`TRUE`,
`FALSE(<property>)`, `UNKNOWN`). `script/svcomp/README.md` and `script/termcomp/README.md` describe
building the images.

### Probabilistic programs (pGCL and SGCL)

A probabilistic or stochastic program is translated into a QFL problem and solved by MuVal<sup>QFL</sup>,
so the configurations are those of the [QFL](#qfl) section. Input: a `.pgcl` or `.sgcl` file, `-p pgcl` or
`-p sgcl`. The SGCL inputs are the benchmark set of Diabolo (https://github.com/fzaiser/diabolo;
Zaiser, Murawski and Ong, *Guaranteed Bounds on Posterior Distributions of Discrete Probabilistic
Programs with Loops*, POPL 2025), included as a submodule:
`git submodule update --init benchmarks/SGCL/bounds/diabolo`.

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p sgcl ./benchmarks/SGCL/bounds/diabolo/benchmarks/geo.sgcl
# valid, ...
```

For `-p pgcl`, only a **bound** query — does the expected value stay within a stated bound, written
`?Ex [e] <= b` (or `<`, `>=`, `>`) at the end of the program — is reduced to a solvable problem.
The example asks whether the number of failures before a fair coin first succeeds has expectation
at most 1, which is exact:

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p pgcl ./benchmarks/pGCL/bounds/simple/geometric_count_bound_valid.pgcl
# valid, ...
```

A program that pays costs with `tick(c)` (`c` a non-negative expression) can bound its runtime instead:
`?Ert [f] <= b` bounds the expected total cost plus `f` at termination, and `?Moment [k][f] <= b` the `k`-th
moment `E[(C + f)^k]` of that total `C + f` (Kura, Urabe and Hasuo, TACAS 2019; `k` a numeral, `k = 1` being
`?Ert`). The example bounds the third moment of a geometric runtime by its exact value 26:

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p pgcl ./benchmarks/pGCL/bounds/simple/moment3_geometric_upper_valid.pgcl
# valid, ...
```

A program that asks for the expected value of an expression itself (`?Ex [e]`, or no query at all)
is reported as an unsupported query rather than silently producing nothing:

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p pgcl ./benchmarks/pGCL/bounds/simple/value_without_bound_refused.pgcl
# unsupported query: this pGCL program asks for the expected value of an expression,
# and only a bound query is reduced to a solvable problem
```

## Transition system verification

### Labeled transition systems

A T2 transition system is reduced to fixpoint logic validity and checked by MuVal. Input: a `.t2`
file, `-p ltsterm`, `ltsnterm`, `ltssafe`, `ltsnsafe`, `ltsbuchi`, `ltsexbuchi` or `ltsterminter`, over mathematical
integers or over bit-vectors as the configuration says ([Bit-vector reading](#bit-vector-reading)).
In these names `n` marks the negated question (`ltsnsafe` asks whether some run reaches the error location, the
negation of `ltssafe`; `ltsnterm` whether some run does not terminate), while `ex` in `ltsexbuchi` marks the
existential question (whether some run visits the Büchi locations infinitely often), which is not the negation of
`ltsbuchi`: both can answer NO, when some runs visit them infinitely often and others do not.

#### Termination verification

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval.json -p ltsterm ./benchmarks/LTS/termination/simple/test.t2
```

#### Non-termination verification

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval.json -p ltsnterm ./benchmarks/LTS/termination/simple/test.t2
```

#### Safety and non-safety verification

```bash
./_build/default/main.exe -c ./config/solver/muval.json -p ltssafe ./benchmarks/LTS/safety/simple/sized_nondet_safe.t2
# YES
./_build/default/main.exe -c ./config/solver/muval.json -p ltsnsafe ./benchmarks/LTS/safety/simple/sized_nondet_safe.t2
# NO
```

#### Büchi verification

A T2 file in the dialect of LTL-VerP (Chatterjee et al., FM 2024) names a set of Büchi locations in a
`BUCHI: {l1, l2, ...};` line after `START`, and may restrict the initial states with `PRE: {condition};`
(a `CUTPOINT: {...};` list there is read and ignored). `-p ltsbuchi` answers YES when every run visits
those locations infinitely often, `-p ltsexbuchi` when some run does; a run is infinite, so a state
without a successor ends none. An LTL property is checked on the product of the program with a Büchi
automaton: that of the property with `ltsbuchi` (exact for a deterministic automaton), that of its
negation with `ltsexbuchi` (YES refutes the property). In this dialect `/` divides exactly by a
constant (`b := (1/2) * b` has no successor from an odd `b`), as LTL-VerP reads it; the field
`t2_division` of the MuVal and MuStrat configurations chooses `["Exact"]` (the default), `["Truncate"]`
(T2's integer division) or `["Refuse"]`. A T2 file without a `BUCHI` line always truncates.

```bash
./_build/default/main.exe -c ./config/solver/muval.json -p ltsbuchi ./benchmarks/LTS/liveness/simple/buchi_branch_univ_no_ex_yes.t2
# NO
./_build/default/main.exe -c ./config/solver/muval.json -p ltsexbuchi ./benchmarks/LTS/liveness/simple/buchi_branch_univ_no_ex_yes.t2
# YES
```

#### Bit-vector reading

The variables of a T2 file are read as mathematical integers or as fixed-width bit-vectors as the
solver configuration's field **`t2_integers`** says:

| `t2_integers` | reading |
| --- | --- |
| `["Mathematical"]` (the default) | every variable an unbounded integer, no wraparound; a `TYPE x: bv(N);` line states no width, and an operation only bit-vectors have (`shl`, `lshr`, `ashr`, `and`, `or`) is refused, naming this field |
| `["Bit_vector", {}]`, or with `{"default_width": W, "default_signed": B}` | every variable a bit-vector of the width its `TYPE` line states, so wraparound is modeled and a property that holds over the integers may fail; a variable or a value whose width nothing states gets the width `default_width` (32 unless stated) and an operation whose signedness nothing states is signed as `default_signed` says (`true` unless stated) |

The field is read by every backend that takes a transition system (`MuVal`, `MuStrat`, `MuCyc`
and the printer), for `-p ltsterm`, `ltsnterm`, `ltssafe`, `ltsnsafe`, `ltsbuchi`,
`ltsexbuchi` and `ltsterminter`; a portfolio's stages must state the same reading. `config/solver/`
has a bit-vector twin of the configurations the bit-vector corpora use: `muval_bv.json`,
`muval_ppm_bv.json`, `muval_yesno_bv.json` and
`printer_bv.json`. Any other configuration reads bit-vectors once `"t2_integers": ["Bit_vector", {}]` is
added to its object; `"t2_integers": ["Bit_vector", {"default_width": 64, "default_signed": false}]`
reads a variable whose width the file does not state as an unsigned 64-bit vector:

```bash
./_build/default/main.exe -c ./config/solver/muval_bv.json -p ltsterm ./benchmarks/LTS/termination/simple/bv_byte_counter_wraps_to_target_term.t2
# YES
```

The direct LLVM IR frontend (`-p llvmsafe`, `llvmterm`, `llvmconc`) reads its integers the same way, by
the field **`integers`** of its own configuration (the file the solver configuration's `frontend.llvmfront` names, `["Mathematical"]` by default or
`["Bit_vector", {}]`, every value then a bit-vector of its LLVM type's width, which IR always states,
so `default_width` is not read there); that configuration's
`int_reading` says how a mathematical integer that leaves its type's range is read, and under
`Bit_vector` only `Wrap_all` (signed arithmetic wrapping, so `nsw` is not read) matters.
`config/llvmfront/bv.json` is the defaults with bit-vectors, and `llvmfront_bv.json`, `bv_wrap_all.json`,
`bv_arbitrary_value.json` and `bv_float_exact.json` are their namesakes with bit-vectors:

```bash
script/fetch_benchmarks.sh llvm-simple-ll   # compiles the LLVM/*/simple .ll from their C sources (Docker)
./_build/default/main.exe -c ./config/solver/muval_yesno_llvmfront_bv.json -p llvmterm ./benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll
# YES
```

The problem names that used to choose this reading (`ltstermbv`, `ltsntermbv`, `ltssafebv`,
`ltsnsafebv`, `ltsbuchibv`, `ltsexbuchibv`, `ltsterminterbv`, `ltsmucalbv`, `ltsrelbv`, `llvmsafebv`,
`llvmtermbv`, `llvmconcbv`) are removed; each is refused with a message naming the plain name and
the field. Temporal (`-p ltsmucal`) and
relational (`-p ltsrel`) verification read their programs over the integers only, and refuse a
configuration whose `t2_integers` is `Bit_vector`.

#### Interactive conditional (non-)termination verification

```bash
./_build/default/main.exe -c ./config/solver/muval_prove.json -p ltsterminter ./benchmarks/LTS/termination/simple/prog2.t2
```

The following interaction example demonstrates conditional termination analysis, which proves that the program [prog2.c](benchmarks/LTS/termination/simple/prog2.c) terminates when the initial value of the variable `x` is 9 or less, and diverges otherwise.

```
timeout in sec: 10
action (primal/dual/unknown/pos/neg/end): primal
v0 <= 8 /\ v0 >= 2
action (primal/dual/unknown/pos/neg/end): primal
1 > v0 \/ v0 <= 8 /\ v0 >= 2
action (primal/dual/unknown/pos/neg/end): primal
v0 <= 9 /\ v0 > 8 \/ 1 > v0 \/ v0 <= 8 /\ v0 >= 2
action (primal/dual/unknown/pos/neg/end): dual
v0 mod 2 != 0 /\ v0 >= 10
action (primal/dual/unknown/pos/neg/end): dual
v0 >= 10
action (primal/dual/unknown/pos/neg/end): primal
v0 <= 9
maximality is guaranteed
```

Here, the `primal` (resp. `dual`) action lets MuVal infer a precondition under which the program terminates (resp. diverges), but note that MuVal does not necessarily return the *weakest* precondition. By repeating sets of `primal` and `dual` actions, it is finally proved that the program terminates if and only if the initial value of the variable `x` is 9 or less.

#### Relational properties of transition systems

A relational property of copies of transition systems (`-p ltsrel`) is under [Copies of transition
systems](#copies-of-transition-systems).

#### Temporal properties of transition systems

`-p ltsmucal` reads a `.mucal` specification naming one program and one temporal property of it. The
program is `(lts "prog.t2")`, a T2 transition system, or a C or LLVM IR file, translated by `llvm2lts`
(see [External tools](#external-tools-optional)); an optional `(init ...)` restricts the initial
states. The property is one of: a modal mu-calculus equation system `(mucal ...)` (Kobayashi,
Nishikawa, Igarashi and Unno, SAS 2019), CTL `(ctl "...")` in T2's syntax, LTL `(ltl "...")`,
`(buchi forall|exists (at l ...))` (every / some run visits the named locations infinitely often), or an
omega-automaton in HOA format `(automaton "prop.hoa" rejects|accepts)` of any acceptance condition
(Buchi, co-Buchi, generalized Buchi, Rabin, Streett, parity, Emerson-Lei), describing the runs it
rejects or accepts. The answer is `valid` when the property holds and `invalid` when it does not.

```
(lts "sas2019_ex4.t2")
(init (and (= x 0) (= y 0)))
(mucal
  (nu X (and (>= (+ x y) 0) (dia Y)))
  (nu Y (dia X)))
```

LTL is checked by default through `ltl3ba`'s automaton of the negation; `muval_ltl_universal.json` uses
Spot's deterministic parity automaton of the formula instead (`ltl2tgba`). An automaton that is not
already a parity automaton in the form CoAR reads, or a nondeterministic automaton of the accepted runs,
is converted by Spot's `autfilt` first. How a dead end, a blocked state or the initial state is read is
configurable (`muval_tl_*.json`, see `config/solver/README.md`).

```bash
./_build/default/main.exe -c ./config/solver/muval.json -p ltsmucal ./benchmarks/LTS/mucal/sas2019_ex4_valid.mucal
./_build/default/main.exe -c ./config/solver/muval.json -p ltsmucal ./benchmarks/LTS/mucal/sas2019_ctl1_ctl_valid.mucal
./_build/default/main.exe -c ./config/solver/muval.json -p ltsmucal ./benchmarks/LTS/mucal/fair_response_dpa_accepts_valid.mucal
```

### Integer transition systems of the Termination Competition

`-p pltsterm` (termination) and `-p pltsnterm` (non-termination) read an integer transition system
in the SMT-LIB2 format of the Termination Competition's ITS category: the program locations are
constants of a declared sort `Loc`, and `init_main` and `next_main` define the initial states and
the transition relation through `cfg_init` and `cfg_trans2`. The answer is `YES` when the property
is proved and `NO` when its negation is. The competition's inputs are the `benchmarks/upstream/term-comp`
submodule.

```bash
git submodule update --init benchmarks/upstream/term-comp
./_build/default/main.exe -c ./config/solver/muval.json -p pltsterm ./benchmarks/upstream/term-comp/Integer_Transition_Systems/From_T2/florian.t2.smt2
# YES
./_build/default/main.exe -c ./config/solver/muval.json -p pltsnterm ./benchmarks/upstream/term-comp/Integer_Transition_Systems/From_T2/consts1nt.t2.smt2
# YES
./_build/default/main.exe -c ./config/solver/mustrat.json -p pltsterm ./benchmarks/upstream/term-comp/Integer_Transition_Systems/From_T2/florian.t2.smt2
# YES
```

### BTOR2 hardware models

A BTOR2 model (`.btor2` or `.btor`, `-p btor2`) is translated into CHC and solved by MuCyc, Spacer
or PCSat. The answer is the Hardware Model Checking Competition's: `sat` when a bad state is
reachable, `unsat` when none is. A model with a liveness (`justice`) property is refused as
unsupported input, and `fair` constraints without one are ignored. `--btor2-witness` (see
[Command-line flags](#command-line-flags)) also writes a counterexample trace.

```bash
./_build/default/main.exe -c ./config/solver/mucyc.json -p btor2 ./benchmarks/BTOR2/safety/simple/counter_unsafe_sat.btor2
# sat
./_build/default/main.exe -c ./config/solver/spacer.json -p btor2 ./benchmarks/BTOR2/safety/simple/counter_safe_unsat.btor2
# unsat
```

## Relational verification and hyperproperties

A **hyperproperty** is a property of a set of runs of **one** system, not of each run alone. **k-safety** asks that
every k-tuple of runs satisfy a relation (non-interference, determinism, monotonicity, symmetry of a comparator); a
**forall-exists** property asks that for all runs of some copies there be a run of another copy (generalized
non-interference). A **relational property** may relate runs of **different** programs: equivalence of two
implementations, refinement of one by another, co-termination of two programs. A property of one function against
itself, such as the commutativity of `mult` (`mult x y = mult y x`), is a hyperproperty (2-safety) stated as a
relation. The constraint-based method of Unno, Terauchi and Koskinen (Constraint-based Relational Verification,
CAV 2021) treats both alike, by k copies of the programs -- k copies of one program, or copies of different ones --
and reduces the property to a predicate constraint satisfaction problem that PCSat solves: an invariant over the
copies' joint state, scheduler predicates that choose which copies step, functional predicates for the existential
copy's choices, and well-founded predicates where termination matters. Five routes reach CoAR's relational
engines:

| you have | how it is read and solved | copies of | where |
| --- | --- | --- | --- |
| a `.rel` specification naming copies, each a **T2 transition system**, a **C** program or **LLVM IR**, and a relation between their final states | `-p ltsrel` generates the CAV 2021 constraints; PCSat (`pcsat.json`) | one program or different ones: each copy names its own file | [Copies of transition systems](#copies-of-transition-systems) |
| an **OCaml** program whose property is an `assert` in `main` or a `[@@@property]` relating its functions | `-p ml` with `rcaml_mucyc_relational.json`: MuCyc's relational proof search, induction over the least fixpoints of the functions' graphs (Unno, Torii and Sakamoto, CAV 2017), not copies | functions of one program: one function against itself or different functions | [OCaml programs, by induction with lemmas](#ocaml-programs-by-induction-with-lemmas) |
| **Horn clauses** stating such a property of the predicates they define, with `:coar-lemma` lemmas | `-p pcsp` with `mucyc_relational.json`: the same search | predicates of one clause system | [Lemmas for the relational proof search](#lemmas-for-the-relational-proof-search) |
| a **hand-written encoding** (`.clp` or `.smt2`) of the CAV 2021 constraints | `-p pcsp` (or `-p pfwncsp`, the same class); PCSat | as encoded: the CAV 2021 paper's benchmarks include co-termination of two different programs | [Hand-written encodings](#hand-written-encodings) |
| a specification of **HyHorn's benchmark suite** (Itzhaky, Shoham and Vizel, ESOP 2024): k-safety or forall-exists of a transition system with observation points | `script/hyhorn_to_pcsp.py` writes pCSP files; `-p pcsp`, PCSat | a control-flow graph per copy | [HyHorn's suite](#hyhorns-suite) |

HyperLTL inputs (AutoHyper's and HyperQB's formats) are not read yet.

### Copies of transition systems

`-p ltsrel` reads a `.rel` specification that names copies of T2 transition systems and the
relation between their runs, generates the predicate constraint problem of Unno, Terauchi and
Koskinen (Constraint-based Relational Verification, CAV 2021), generalized from two programs to k
copies, and solves it with PCSat (`pcsat.json`, the default for this class):

```
(property tsgni)                       ; or ksafety, coterm, tigni; optional
(copies (P1 "prog.t2") (P2 "prog.t2")) ; each may also say forall|exists insensitive|sensitive
(pre  (= low_1 low_2))                 ; SMT-LIB terms; variable v of copy i is v_i
(post (= x_1 x_2))
```

A copy may also be a C program (`.c`, `.i`, compiled by clang 19 with Athena's flags) or LLVM IR (`.ll`, `.bc`),
translated to a transition system by llvm2lts for the termination property, so that returning from `main` is the
copy's final state; its integers are mathematical, a `__VERIFIER_nondet_*` is any integer, and a global that is only
declared has an arbitrary initial value, which is how such a copy states its inputs. A build without llvm2lts refuses
such a copy. How the existential copies' choices are generated and how far a C or LLVM IR copy's translation is cut
down are the frontend choices `rel_choice` and `rel_variables` ([Frontend choices in the
configuration](#frontend-choices-in-the-configuration)). Every copy is read over the integers, and a configuration
whose `t2_integers` is `Bit_vector` is refused ([Bit-vector reading](#bit-vector-reading)).

The property: for all runs of the universal copies from a `pre` state that reach final states (a
final state is one at a location no transition leaves), there are runs of the existential copies
whose final states satisfy `post`; a `sensitive` existential copy's run must terminate, and a
`sensitive` universal copy must terminate whenever every insensitive universal copy has. The
universal copies come first. `sat` means the property holds. `printer.json` prints the generated
problem as a `.clp` file, which `-p pcsp` reads back:

```bash
./_build/default/main.exe -p ltsrel ./benchmarks/LTS/rel/TI_GNI_hFF_sat.rel
./_build/default/main.exe -c ./config/solver/printer.json -p ltsrel ./benchmarks/LTS/rel/TI_GNI_hFF_sat.rel
```

### OCaml programs, by induction with lemmas

`rcaml_mucyc_relational.json` checks a program whose property is an `assert` in `main` (no `[@@@assert]`
needed) by the relational proof search of MuCyc: induction over the least fixpoints of the functions'
graphs (Unno, Torii and Sakamoto, CAV 2017). A property relating functions can also be stated directly, and a
lemma the proof needs is stated the same way, both about the file's top-level functions by application:

```ocaml
[@@@property "forall x y r1 r2. mult x y = r1 => mult_c x y = r2 => r1 = r2"]
[@@@lemma "forall x y r. mult x y = r => mult (x - 1) y = r - y"]
```

The formula is OCaml expression syntax (integers, constructors, `+ - * / mod`, comparisons, `&&`, `||`,
`not`, `<=>`) with `=>` for implication and an optional `forall` prefix. An equation `f a1 ... an = t` whose
other side is not an application says that `f a1 ... an` can evaluate to `t`; any other application stands for
each value it returns, so an application without a value makes its atom vacuous. A property is a goal and may
mention an application's value only as a premise (`f x = r => ...`). A function applied to fewer or more
arguments than it takes, or a name that is not a top-level function (a parameter, a local, a library
function), is refused: a lemma with a line on stderr, a property by stopping. **A lemma is a claim, never an
assumption**: the search first proves it by the same rules, using only the lemmas proved before it, and uses it
only then; each one's outcome is a line on stderr. A lemma about `f` speaks about `f`'s whole graph: it is
proved about an instance of `f` that admits every argument and reaches the copies the program uses through the
proved fact that each is contained in it. A call can be labeled, `(f a1 ... an [@copy lbl])`, and the notation
then names that call's copy: `f@lbl` is `f` restricted to the arguments of that call and of the recursive calls it
starts, and `called f@lbl a1 ... an` holds of exactly those argument tuples -- for a loop written as a
tail-recursive function, its reachable states. `f@def` names the whole graph, as `f` does.

```ocaml
let mult_c x y = (loop y x y 0 [@copy entry])
[@@@lemma "forall c x y r. called loop@entry c x y r => c >= 1 => called loop@entry (c - 1) x (y - 1) r"]
```

A label no call carries, a label not on a call of a top-level function, a label written on two calls, and `called`
of an unlabeled function are refused with a line on stderr. An attribute RCaml does not read (`[@@@types]`,
`[@@@hccs]`, `[@@@option]` of other tools) is named once on stderr and ignored.

A question that needs predicates of its own -- such as a loop given as Horn clauses rather than as a function --
is stated as a block of Horn clauses over the file's functions, `[@@@chc "..."]`: each clause `p a1 ... an :- body.`
(or the fact `p a1 ... an.`) defines an auxiliary predicate `p`, and each query `?- body.` is a goal, answered `valid`
when no query body holds of the least predicates the clauses define. A body is a formula of the notation above in
which an auxiliary predicate applied to its arguments is an atom; every variable of a clause is universal in it,
and a lemma may speak about the block's predicates. A predicate named like a top-level function, and a file with
two blocks, are refused.

```ocaml
[@@@chc
"i c x y r :- c = y && r = 0.
 i c' x y r' :- c' = c - 1 && r' = r + x && i c x y r && c <> 0.
 mult_c x y r :- i 0 x y r.
 ?- mult x y = r1 && mult_c x y r2 && r1 <> r2."]
[@@@lemma "forall c x y r. i c x y r => c >= 1 => i (c - 1) x (y - 1) r"]
```

```bash
./_build/default/main.exe -c ./config/solver/rcaml_mucyc_relational.json -p ml ./benchmarks/OCaml/relational/simple/mult_commutative_with_lemma_true_valid.ml
# valid,-1  @assert type_of(main) <: int -> int -> unit [#1]
```

### Hand-written encodings

`benchmarks/pfwnCSP/cav2021rel/` holds the benchmarks of the CAV 2021 paper's Table 1, each named after its row and
its true verdict, with further variants under `coterm/`, `hinted/`, `negative/` and `split/`.
`artifacts/cav21ae_rel/exp.sh` runs the table under PCSat's default configuration at 1200 s per file; its README
says how the files differ from the paper's (hint variants, encodings made sound) and that the default configuration
no longer needs the hints or the per-benchmark configurations the paper used:

```bash
./_build/default/main.exe -c ./config/solver/pcsat.json -p pcsp ./benchmarks/pfwnCSP/cav2021rel/DoubleSquareNI_hFF_sat.clp
```

The expected answer is the suffix of the file name; a run may take minutes.

### HyHorn's suite

HyHorn's artifact (Zenodo record 10449234, CC-BY-4.0) ships its suite only inside a Docker image, as Python classes
of HyHorn's own language: a control-flow graph per copy, a precondition, an observation point per copy and the
property observed there. The fetch streams the image without running it, and the converter reads the
specifications as Python syntax trees, never executing the artifact's code, and refuses anything outside the subset
it interprets:

```bash
./script/fetch_benchmarks.sh hyhorn                     # benchmarks/upstream/hyhorn/ (54 files, checked by sha256)
OUT=benchmarks/upstream/hyhorn-pcsp
python3 -I script/hyhorn_to_pcsp.py --hyhorn benchmarks/upstream/hyhorn --out "$OUT" --z3 z3
./_build/default/main.exe -c ./config/solver/pcsat.json -p pcsp "$OUT"/forall_exists/p1_gni.smt2
```

It writes 34 files, `ksafety/` (17: Table 1a's 16 rows as 17 runs) and `forall_exists/` (17: Table 1b's 15 rows,
`counter_negate` and `sum_nondet`), and `conversion_dsl.tsv`, one row per instance; `--list` prints the suite and
`--only NAME ...` converts some of it. Z3 (`--z3`) is asked only whether each copy's step relation is total. The
96 comparator instances of the paper's Appendix A are read through HyHorn's bundled Pdsc front end, whose variable
renaming heuristics build their preconditions, so they need that front end run once:
`script/hyhorn_pdsc_dump.py` (a Python with `z3-solver` and `bitstring`, on the image's whole `/hyhorn` directory)
writes a JSON dump, and `--pdsc-json DUMP` adds them under `comparators/`.

**The encodings.** A k-safety specification becomes the paper's own constraint system before its transformation to
CHCs (its Fig. 4a; the paper's Theorem 2: satisfiable exactly when the property holds), with one scheduler predicate
per non-empty set of copies and a disjunctive clause saying some schedule applies, which PCSat takes directly. A
forall-exists specification becomes the verification game of Beutner and Finkbeiner (CAV 2022) on the system with
every nondeterministic choice made a label: in each round the universal copies' next states are given, and the
verifier answers with a schedule and, when the existential copy moves, with its successor, stated as an existential
in the clause's head (PCSat introduces a functional predicate for it). Every copy's step relation is completed with
a stay-put step where no step is enabled, as the paper assumes; this changes the property of `sum_nondet`, whose
stuck state is observed. HyHorn's proof hints (predicate abstraction, projections, restrictions) are not part of
the property and are not emitted; `squares_sum` keeps HyHorn's model of `a*a` by a constrained nondeterministic
value, so it is HyHorn's abstraction of the program.

**The flags.** Five rewrites of the encoding are chosen by flags; four are on by default. Each file's header names
the ones that acted (the header calls them all exact, which on a forall-exists file overstates the two sound ones).

| flag (default) | what it does | k-safety | forall-exists |
| --- | --- | --- | --- |
| `--reduce-locations` (on) | removes control nodes that are not observation points, merging their edges | exact | exact (a node with one edge and no assume or choice only) |
| `--bool-pc [MAXBITS]` (on, 2) | a copy's location as at most MAXBITS Booleans | exact | exact |
| `--guard-final` (off) | no scheduling obligation once every copy is at its terminal self-loop | exact | exact |
| `--large-block` (on) | a copy moves from one synchronisation point to the next in one step | exact | **sound, not equisatisfiable** with the per-edge game: the existential copy sees a universal copy's whole block before it answers, and cannot stop inside its own |
| `--arbiter-state` (on) | the scheduler predicates read the state, not the universal copies' next states | does not act | **sound**: a strengthening |

`--no-large-block --no-arbiter-state` give the per-edge game, and `--no-reduce-locations --no-bool-pc` as well give
the plain encoding with an integer location over every node. The comparators are emitted without any rewrite.
`--guard-final` is off because it lost one instance in measurement.

**What the answers mean** (the property is the specification as the converter reads it):

| file | `sat` | `unsat` |
| --- | --- | --- |
| k-safety | the property holds | the property fails |
| forall-exists | the property holds | **nothing**: the game semantics is incomplete for forall-exists properties, and the default encoding is not equisatisfiable with the per-edge game, so it does not even say that game is lost |

`unknown` and `timeout` are, as everywhere, no answer.

**Results.** On 2026-11-27, the 34 files in the converter's default encoding under `config/solver/pcsat.json`, 300 s
and a 6 GB memory cap per run, 3 runs per file, on develop at `6757dc082f`: **18 of the 34 solved** (`sat` in at
least 2 of the 3 runs; the per-edge encodings with only the exact rewrites solved 14); every answer was `sat`.
Unsolved: k-safety `array_insert_w_real_array`, `array_int_mod`, `double_square_ni`, `mult_dist`, `mult_equiv` and
`squares_sum` (0 of 3 here, 3 of 9 over three encodings that give it identical clauses: a draw), and forall-exists `async_gni`, `compiler_opt_2`, `counter_diff`,
`counter_negate`, `counter_sum`, `non_det_add`, `paper_fig3`, `refine`, `refine_2`, `sum_nondet`. On the same rows
the paper (20 minutes per instance) reports HyHorn with predicate abstraction solving 31 of 31 and without it 19.
The 96 comparator instances were run once each on 2026-11-02 at 120 s under the configurations of that date
(the develop binary of that date, md5 `6f2b642f`): 1 of 96 answered (`IsoSprite-false-v1` property 1, `unsat`, as in the paper); they have not
been re-run under the current default. None of these runs gave PCSat any of HyHorn's hints.

## Constraint solving

### CHC and its extensions

Constrained Horn clauses (CHC) and their extensions — $`\forall\exists`$CHC, $`\forall`$CHC,
pCSP, pfwnCSP and the (D)QpCSP hierarchy — are solved by PCSat. Input: a `.smt2` or `.clp` file.
`-p` accepts every class name of the (D)QpCSP hierarchy for this one problem class — `chc`,
`qchc`, `dqchc`, `qechc`, `dqechc`, `pcsp`, `qpcsp`, `dqpcsp` (also `q-pcsp`, `dq-pcsp`),
`pfwcsp`, `pfwncsp` — so a file can be run under the name of the class it belongs to; the name is
documentation, and the front end and solver do not differ.

```bash
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p pcsp ./benchmarks/CHC/simple/sum.smt2
```

#### Quantifiers in clauses

**Existentially quantified CHC** has a term variable quantified existentially in a head,
`forall x. B => exists y. H`. PCSat skolemizes it and represents the witness as a *functional*
predicate (kind FN), which is what pfwCSP adds over pCSP — so the answer to the following command
reports `(kinds (FN 2))`, the two witnesses:

```bash
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p pcsp ./benchmarks/ECHC/bar.smt2
```

**Universally quantified CHC** has an unknown in the scope of a `forall` in a *body*. It is the
same demand at the opposite polarity — `(forall y. phi) => H` is `(exists y. not phi) or H` — and
is discharged the same way, by skolemizing into a functional predicate:

```bash
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p pcsp ./benchmarks/DQpfwCSP/pred_poly_unknown_inst_sat.smt2
```

MuCyc solves universally quantified CHC directly, without skolemizing: `mucyc_uchc.json` selects a
property-directed procedure that unfolds the system to growing depth and keeps over- and under-approximations of
each predicate's levels, refined by model-based term selection and model-based projection, so that every query is
quantifier-free except the test that a level is closed, which MuCyc's QSAT solver decides. It answers `sat` when a
level is closed and `unsat` on a refutation at the goal, and is incomplete both ways (the same configuration also
answers `-p ltsterm`):

```bash
./_build/default/main.exe -c ./config/solver/mucyc_uchc.json -p pcsp ./benchmarks/UCHC/nonterm_countdown_or_diverge_sat.smt2
# sat
```

When every universal in a body ranges over finitely many values that equations of its guard define (the bounded
fragment of Faella and Parlato, AAAI 2023), `mucyc_uchc_unfold_spacer.json` unfolds each universal premise into its
instances and hands the resulting plain Horn clauses to Spacer; outside that fragment it answers `unknown` with the
reason. MuVal (`muval.json`) also takes such an input, solving the assertions as written as a fixpoint-logic validity
problem, and `printer_uchc_muclp.json` prints that problem.

```bash
./_build/default/main.exe -c ./config/solver/mucyc_uchc_unfold_spacer.json -p pcsp ./benchmarks/UCHC/bounded_unfolding/countdown_by_one_or_two_terminates_unsat.smt2
# unsat
```

A quantifier inside a clause whose scope holds only universal symbols and theory atoms is
neither of these: it is an ordinary quantified *constraint*, and it is passed to the SMT
solver as it stands rather than skolemized. The second command below is a quantified /
dependently quantified pCSP:

```bash
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p pcsp ./benchmarks/pfwnCSP/simple/max.clp
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p dqpcsp ./benchmarks/DQpfwCSP/handcrafted/indirect_dependency.smt2
```

#### Universally quantified sorts and functions ((D)QpCSP)

A **QpCSP** quantifies sorts and functions universally in front of the unknowns, and a **DQpCSP**
additionally says, for each unknown, which universals it may depend on (Henkin quantification,
as in DQBF). Such a problem is **satisfiable when every interpretation of the universal sorts and
functions — a universal sort ranging over every non-empty set — and every model of the background
theory admits an interpretation of the unknowns that makes every assertion true**, an unknown seeing
only the universals of its dependency set. This is not plain SMT-LIB satisfiability, which asks for
*some* model. The forms the reader adds for it are below; `(set-logic QHORN)` and
`(set-logic DQHORN)` name the two classes and, like `HORN`, make every plain `declare-fun` an
unknown to solve for (under an ordinary SMT-LIB logic it is an uninterpreted symbol instead).

| form | meaning |
| --- | --- |
| `(declare-forall-sort a)` | a sort universally quantified over every non-empty set |
| `(declare-forall-sort a :min-card k)` | the same, plus `k` universal constants `#card_a_0` … `#card_a_{k-1}` of sort `a`, declared distinct as a premise of every later assertion that mentions one; the clauses may use these names |
| `(declare-forall-fun f (S1 … Sn) S)` | a universally quantified function (a predicate when `S` is `Bool`, a constant when there are no arguments) |
| `(declare-forall-fun f (S1 … Sn) S :law φ)` | the same, with the law `φ` inserted as a premise into every later assertion that reaches `f`, directly or through the definitions it applies; a law written with free variables is instantiated at the clause's variables of the same names, a closed one (with its own `forall`) is nested whole |
| `(declare-fun P (S1 … Sn) Bool)` | an unknown that depends on every `Bool`-valued `declare-forall-fun` declared before it, so declaration order is the quantifier prefix |
| `(declare-dep-exists-fun P (f1 … fk) (S1 … Sn) Bool)` | an unknown that depends on exactly the universals `f1 … fk` (of any result sort), which may be incomparable with another unknown's set |

The four examples below are, in order: two unknowns, each depending on a different universal
predicate; a universal sort with at least two elements; the same clauses without the distinctness
premise, which a one-element sort refutes; and a universal function with a law, reached through a
`define-fun`.

```bash
./_build/default/main.exe -c ./config/solver/pcsat.json -p dqpcsp ./benchmarks/DQpCSP/handcrafted/dep_incomparable_slack_sat.smt2
# sat,0
./_build/default/main.exe -c ./config/solver/pcsat.json -p qpcsp ./benchmarks/DQpCSP/handcrafted/card2_mincard_sugar_sat.smt2
# sat,0
./_build/default/main.exe -c ./config/solver/pcsat.json -p qpcsp ./benchmarks/DQpCSP/handcrafted/card2_constants_nopremise_unsat.smt2
# unsat,0
./_build/default/main.exe -c ./config/solver/pcsat.json -p qpcsp ./benchmarks/DQpCSP/handcrafted/law_through_define_fun_sat.smt2
# sat,0
```

The corpora are divided by class: `benchmarks/DQpCSP/handcrafted/` (universal sorts, functions
and dependency sets), `benchmarks/DQpfwCSP/` (a term variable quantified existentially in a head,
which leaves the (D)QpCSP class and is skolemized into functional predicates), `benchmarks/ECHC/`
and `benchmarks/UCHC/` (the existential-in-head and universal-in-body cases shown above). All of
them run under `-p pcsp` or any of its other names.

#### Predicate kinds

A **kind** is a condition on an individual solution of an unknown, which a CHC format has no place
for; the reader takes one declaration per kind, each declaring a `Bool`-valued unknown. Arguments
are written as for `declare-fun`; positions are 0-based.

| declaration | the solution `P` must be |
| --- | --- |
| `(declare-fnp P (S1 … Sn T) Bool)` | functional: for every `x̄` exactly one `y` with `P(x̄, y)` |
| `(declare-wfp R (S̄ S̄) Bool)` | well-founded: the relation `R(x̄, ȳ)` between the two halves of its arguments has no infinite chain |
| `(declare-dwfp R (S̄ S̄) Bool)` | disjunctively well-founded: contained in a finite union of well-founded relations |
| `(declare-totp (i1 … ik) P (S1 … Sn) Bool)` | total in positions `i1 … ik`: for every value of them some value of the others makes `P` true; `()` asks for non-emptiness |
| `(declare-nep P (S1 … Sn) Bool)` | non-empty; the same as `(declare-totp () P …)` |
| `(declare-uniqp j prov P (S1 … Sn) Bool)` | single-valued in position `j` (possibly partial); `prov` says why: `declared` (part of the problem), `entailed` (the clauses imply it in every solution), `least-model` (the clauses make the predicate single-valued in their least model) |
| `(declare-admp P …)`, `(declare-admcp P …)`, `(declare-integp P …)` | admissible (without and with conditioning) and integrable: the kinds RCaml's verification of higher-order probabilistic programs generates (ICFP 2024, in the References) |

Under `HORN`, a `declare-fun` with an `Int` or `Real` result is a function to synthesize, and a
nullary one of sort `RegLan` a regular expression (see [Regular expression
synthesis](#regular-expression-synthesis)).

The three examples below are, in order: `R(x, x - 1)` for `x > 0` is contained in a well-founded
relation; a relation forced to contain a 2-cycle is not well-founded; and a functional predicate
whose clause leaves two witnesses per argument.

```bash
./_build/default/main.exe -c ./config/solver/pcsat.json -p pcsp ./benchmarks/pfwnCSP/simple/wf_countdown_sat.smt2
# sat,1
./_build/default/main.exe -c ./config/solver/pcsat.json -p pcsp ./benchmarks/pfwnCSP/simple/wf_int_2cycle_unsat.smt2
# unsat,1
./_build/default/main.exe -c ./config/solver/pcsat.json -p pcsp ./benchmarks/pfwnCSP/simple/fn_two_witness_window_sat.smt2
# sat,0
```

`benchmarks/pfwnCSP/simple/` has an input per kind, with the expected answer in its name. Not all
of them are answered within a minute by the default configuration (`ne_forced_total_sat`,
`tot_abs_witness_sat`, `dwf_two_cycle_sat` were not).

#### Candidate atoms

`(set-info :candidates (P ((x1 S1) … (xn Sn)) (A1 … Ak)))`, after `P` is declared, offers the
formulas `A1 … Ak` over `x1 … xn` as building blocks for `P`'s solution. They are hints: they are
never asserted and leave the set of solutions unchanged, and a solver that does not know the
keyword may skip it, since `set-info` with a keyword the standard does not define is standard
SMT-LIB.

#### Lemmas for the relational proof search

`(set-info :coar-lemma (forall ((x Int) ...) phi))`, after the predicates `phi` names are declared, states a
lemma about the least solution, for MuCyc's relational proof search (`mucyc_relational.json`) only; the
named form `(define-fun L ((x Int) ...) Bool phi)` with `(set-info :coar-lemma L)` means the same. **A lemma
is a claim, never an assumption**: the search proves it before using it and drops it otherwise, reporting
each outcome on stderr, so a false lemma can cost time but never an answer. Every other solver ignores it,
and both forms are standard SMT-LIB that other solvers may skip (z3 prints an error line for the first form's
s-expression value and goes on; it accepts the second silently).

```bash
./_build/default/main.exe -c ./config/solver/mucyc_relational.json -p pcsp ./benchmarks/CHC/relational/simple/mult_commutative_with_lemma_sat.smt2
# sat
```

#### Other backends: MuCyc, Spacer and HoIce

MuCyc solves CHC by cyclic-proof search. Its configurations, in the order of the commands below:

| configuration | file |
| --- | --- |
| `Ind(Ret(F, MBP(0)))` | `mucyc_returnF_mbp0_indNF.json` |
| `Ind(Yld(T, MBP(1)))` | `mucyc_yieldTT_mbp1_indNF.json` |
| `Ret(F, MBP(0))` | `mucyc_returnF_mbp0.json` |
| `Yld(T, MBP(1))` | `mucyc_yieldTT_mbp1.json` |
| `Solve` | `mucyc.json` |

```bash
./_build/default/main.exe -c ./config/solver/mucyc_returnF_mbp0_indNF.json -p pcsp ./benchmarks/CHC/simple/sum.smt2
./_build/default/main.exe -c ./config/solver/mucyc_yieldTT_mbp1_indNF.json -p pcsp ./benchmarks/CHC/simple/sum.smt2
./_build/default/main.exe -c ./config/solver/mucyc_returnF_mbp0.json -p pcsp ./benchmarks/CHC/simple/sum.smt2
./_build/default/main.exe -c ./config/solver/mucyc_yieldTT_mbp1.json -p pcsp ./benchmarks/CHC/simple/sum.smt2
./_build/default/main.exe -c ./config/solver/mucyc.json -p pcsp ./benchmarks/CHC/simple/sum.smt2
```

The external solvers Spacer (inside Z3) and HoIce are wrapped for plain CHC (build `hoice` and
place it in the current directory for the second):

```bash
./_build/default/main.exe -c ./config/solver/spacer.json -p chc ./benchmarks/CHC/simple/sum.smt2
# sat
./_build/default/main.exe -c ./config/solver/hoice.json -p chc ./benchmarks/CHC/simple/sum.smt2
# sat
```

MuVal and MuStrat take the same inputs (`muval.json`, `mustrat.json`), reducing the clauses to a fixpoint-logic
validity problem; that problem has no place for a predicate kind, so an input that declares a kind other than the
ordinary one is refused. `polyqent_templ.json` (`-p pcsp` only) instantiates each unknown with one fixed template with
real parameters, the shapes of the admissible predicates RCaml's verification of probabilistic programs generates,
and hands the resulting polynomial quantified entailments to the external PolyQEnt; it answers `unknown` for an
unknown its templates do not cover.

### CHC maximization

OptPCSat solves CHC while maximizing an objective. Input: a `.smt2` file, `-p chcmax`.

```bash
./_build/default/main.exe -c ./config/solver/dbg_optpcsat_nc_pcsat_improver.json -p chcmax ./benchmarks/CHC/popl2023opt/test2.smt2
```

The configuration's `side_conditions` restricts which solutions count: `NoSideCond` (the `optpcsat_nc*.json` files and
the default), `NonTrivial` (`optpcsat_nt*.json`: every optimized predicate is non-empty) and `NonVacuous`
(`optpcsat_nv*.json`: also, every clause with a head predicate whose body predicates are all optimized is satisfied
non-vacuously, some values making its whole body, constraint included, true; a clause with one body predicate
and a constant constraint is exempt).

### Polynomial quantified entailments

A system of polynomial quantified entailments (PQE) asks for values of some unknowns under which every assertion
holds, each assertion a polynomial constraint over the unknowns or an entailment `forall x. phi => psi` between
polynomial constraints. Input: a `.smt2` file in the input language of PolyQEnt (Chatterjee et al., ATVA 2025),
`-p pqe`. The default configuration, `pqe.json`, encodes each entailment by positivity certificates
(Farkas/Motzkin and Handelman of degree 1, and, only where those give no checked answer, Putinar's sum-of-squares
multipliers of degree 2; the encoder the QFL default uses) and decides them with Z3; the external
PolyQEnt is not needed. The answer has PolyQEnt's shape: `sat`, `unsat` or `unknown` on the first line and, after
`sat`, the line `Model:` and one line `name: value` per unknown. `unsat` is answered only where the certificates are
complete (an entailment affine in its universals); elsewhere a system with no certificate is `unknown`, and a line
on standard error says so.

```bash
./_build/default/main.exe -p pqe ./benchmarks/PQE/simple/handelman_square_below_one_sat.smt2
# sat
# Model:
# c: 1.0
./_build/default/main.exe -p pqe ./benchmarks/PQE/simple/scaled_point_at_origin_unsat.smt2
# unsat
```

`pqe_native_deg2.json` and `pqe_native_deg3.json` raise the Handelman degree, and `polyqent_deg1.json` runs the
external PolyQEnt on the same input (see [External tools](#external-tools-optional)).

### Syntax-guided synthesis

PCSat solves SyGuS problems of the INV and CLIA tracks. Input: a `.sl` file, `-p sygus`.

```bash
git submodule update --init benchmarks/upstream/sygus-comp/
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p sygus ./benchmarks/upstream/sygus-comp/comp/2017/CLIA_Track/fg_max2.sl
```

### Regular expression synthesis

PCSat synthesizes a regular expression declared as a nullary unknown of sort `RegLan`.

```bash
./_build/default/main.exe -c ./config/solver/dbg_pcsat.json -p pcsp ./benchmarks/SyGuS/regex/ex1.smt2
```

## Fixpoint logic

### muArith and muCLP

Validity of a muArith or $`\mu`$CLP formula. Input: a `.hes` file, `-p muclp` (or `-p muclpinter`
for the interactive mode).

A `.hes` file may open with SMT-LIB `declare-datatypes`/`declare-datatype` commands. A datatype's
name is then a sort (`(l: L)`), its constructors and selectors are applied like predicates
(`cons x l`, `hd l`; a constructor without fields is a constant; an application binds tighter than
every operator, so `hd l >= 1` and `p = cons x l` need no parentheses), and `is_C t` tests for the
constructor `C` unless a predicate of that name is defined. Parametric datatypes are not supported
(`benchmarks/muCLP/simple/datatype_list_*.hes`). The printer (`-c config/solver/printer.json`) writes the
declarations back, so a printed problem reads back. Independently of datatypes, a quantifier stands only at the
start of a formula or inside parentheses: `n >= 0 => (exists (l: L). Len l n)` reads, and the same
without the parentheses is a syntax error.

Integer and real terms are never mixed implicitly: an `int` term meets a `real` one only through the
explicit conversion `to_real t` (SMT-LIB's `to_real`; also spelled `int_to_real`, which is what the printer
writes), an application whose argument is atomic, as in `x >=. to_real (m + 1)`
(`benchmarks/muCLP/simple/to_real_int_bound_nu_valid.hes`). Real arithmetic and comparisons may be written
with a dot (`+.`, `>=.`, `real(1)`), as the printer writes them, or bare (`+`, `>=`, `1.0`).

Arrays: `D ->> E` is the sort of arrays from `D` to `E` (SMT-LIB's `(Array D E)`; right-associative, so
`int ->> int ->> bool` is an array of arrays, and an array-sorted index is parenthesized, `(int ->> int) ->> real`),
`a[i]` reads, `store a i v` writes and `const v` is the constant array (its index sort comes from where it stands).
These are the term printer's spellings, so a printed problem reads back. A read of an array of Booleans stands as a
formula (`s[x]` is `s[x] = tt`), so a set over `D` is a `D ->> bool`. An array is the exact encoding of a total
function `D -> E`, since equality of arrays is extensional; there is no `lambda`. An uninterpreted function or
predicate is declared before the query, `declare-forall-fun (f: int ->> int) (p: int ->> bool);`, and read as a
variable universally quantified over the whole problem: every predicate takes the declared variables as its first
parameters and passes them on unchanged, and the query is closed by `forall` over them, which is exact since no
equation changes them (`benchmarks/muCLP/simple/array_*.hes`, `uninterpreted_*.hes`).

Bit-vectors, in the term printer's spellings, so that a printed bit-vector problem (the direct route's `C_BV`
reading, an LTS printed in bit-vector mode) reads back. Every operator names its width, and a signed or unsigned one
its signedness (`s`, `u`), and SMT-LIB's operator of that width and signedness is meant:

| written | meaning (SMT-LIB) |
| --- | --- |
| `bv8` | the sort `(_ BitVec 8)`; `bv8` is still a variable name where a variable stands |
| `0b00000101` | the literal 5 of width 8: its width is its number of digits |
| `x add8 y`, `x sub8 y` | `bvadd`, `bvsub` (at the level of `+`) |
| `x mul8 y`, `x sdiv8 y`, `x udiv8 y`, `x srem8 y`, `x urem8 y`, `x smod8 y` | `bvmul`, `bvsdiv`, `bvudiv`, `bvsrem`, `bvurem`, `bvsmod` (at the level of `*`) |
| `not8 x`, `neg8 x` | `bvnot`, `bvneg` |
| `and8 x y`, `or8`, `xor8`, `nand8`, `nor8`, `xnor8`, `shl8`, `lshr8`, `ashr8` | `bvand`, ..., `bvshl`, `bvlshr`, `bvashr` (operands atomic, as for any application) |
| `extract16[7:0] x`, `sext8+8 x`, `zext8+8 x`, `concat8,8 x y` | `(_ extract 7 0)`, `(_ sign_extend 8)`, `(_ zero_extend 8)`, `concat` (the width is the operand's) |
| `int_to_bv8 n`, `bv_to_sint8 x`, `bv_to_uint8 x` | `(_ int2bv 8)`, and `x` read as a signed or unsigned integer |
| `x sle8 y`, `sge8`, `slt8`, `sgt8`, `ule8`, `uge8`, `ult8`, `ugt8` | `bvsle`, ..., `bvugt` |

A width or signedness the term does not carry is printed and read as `?` (`bv?`, `add?`, `?le?`, `?0b0101`), and
taken as 32 bits and signed. A literal or operator of another width than its operands is refused. The spellings with a
width were identifiers before (`and8`, `sle8`); the bare words (`and`, `not`, `rem`) keep their meaning
(`benchmarks/muCLP/simple/bitvector_*.hes`).

#### SMT-LIB2 fixpoint form

`-p muclp` also reads an `.smt2` file in the input format of MuFolder (Kobayashi, Fedyukovich and Gupta,
*Fold/Unfold Transformations for Fixpoint Logic*, TACAS 2020): SMT-LIB2 in which two declared Boolean constants,
`mu` and `nu`, mark an equation as a least or a greatest fixpoint, as in
`(assert (and nu (forall ((x Int)) (= (P x) (P (+ x 1))))))`. Every other `assert` is part of the query, so the file
asks whether the query is valid in the solution of the equations, which is not what an SMT solver would read from it.
A definition without a marker must not be recursive (it has one solution, whatever the marker); a recursive one is
refused. The reader also takes `declare-datatypes`, `define-fun-rec`, `declare-forall-fun` (optionally with a
`:law`, a formula the declared function is assumed to satisfy) and the `:candidates` hints of
[Candidate atoms](#candidate-atoms). The examples are `benchmarks/muCLP/simple/smt2_*.smt2`, the expected answer in
each name; the two `smt2_marker_successor_loop_*` files differ only in the marker.

```bash
./_build/default/main.exe -c ./config/solver/muval.json -p muclp ./benchmarks/muCLP/simple/smt2_marker_successor_loop_nu_valid.smt2
```

`benchmarks/muCLP/tla/tlaplus_examples/` holds the problems generated from the specifications of
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT-licensed): a directory per specification, a file per
problem (a type invariant, a safety property, deadlock freedom, a liveness property), whose suffix is the verdict
`muval_tla.json` gave. That configuration is MuVal with the PCSat configuration `pcsat_muval_tla.json`, set up for such problems.

```bash
./_build/default/main.exe -c ./config/solver/muval_tla.json -p muclp ./benchmarks/muCLP/tla/tlaplus_examples/CoffeeCan__CoffeeCan/domain_safety_valid.smt2
```

#### MuVal

MuVal runs in one of several modes, in the order of the commands below:

| mode | configuration |
| --- | --- |
| primal | `dbg_muval_prove.json` |
| dual | `dbg_muval_disprove.json` |
| parallel with clause exchange | `dbg_muval.json` |
| MuVal<sub>PPM</sub>, parallel with clause exchange | `dbg_muval_ppm.json` |

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval_prove.json -p muclp ./benchmarks/muCLP/popl2023mod/sas2019_ctl1.hes
./_build/default/main.exe -c ./config/solver/dbg_muval_disprove.json -p muclp ./benchmarks/muCLP/popl2023mod/sas2019_ctl2b-invalid.hes
./_build/default/main.exe -c ./config/solver/dbg_muval.json -p muclp ./benchmarks/muCLP/popl2023mod/sas2019_ctl1.hes
./_build/default/main.exe -c ./config/solver/dbg_muval_ppm.json -p muclp ./benchmarks/muCLP/popl2023mod/sas2019_ctl1.hes
```

#### MuVal, interactive conditional mode

```bash
./_build/default/main.exe -c ./config/solver/muval_prove.json -p muclpinter ./benchmarks/muCLP/popl2023mod/sas2019_lines1.hes
```

The following is an example of using MuVal to interactively prove that there is no input that satisfies the given $`\mu`$CLP query.

```
timeout in sec: 10
action (primal/dual/unknown/pos/neg/end): dual
m mod 2 = 0 /\ m <= 0 /\ m - n >= 0 /\ 1 > m - n
action (primal/dual/unknown/pos/neg/end): pos
positive examples: m > 0
action (primal/dual/unknown/pos/neg/end): dual
m >= 1 \/ m mod 2 = 0 /\ m - n >= 0 /\ 1 > m - n
action (primal/dual/unknown/pos/neg/end): unknown
1 > m /\ (0 > m - n \/ m mod 2 != 0 \/ 1 <= m - n)
action (primal/dual/unknown/pos/neg/end): pos
positive examples: 1 > m /\ 1 <= m - n
action (primal/dual/unknown/pos/neg/end): dual
m >= 1 \/ 0 > n - m \/ m mod 2 = 0 /\ m - n >= 0
action (primal/dual/unknown/pos/neg/end): unknown
0 <= n - m /\ 1 > m /\ (m mod 2 != 0 \/ 0 > m - n)
action (primal/dual/unknown/pos/neg/end): pos
positive examples: 0 <= n - m /\ 1 > m /\ m mod 2 != 0
action (primal/dual/unknown/pos/neg/end): dual
m - n >= 0 \/ m mod 2 != 0 \/ m >= 1
action (primal/dual/unknown/pos/neg/end): unknown
m mod 2 = 0 /\ 0 > m - n /\ 1 > m
action (primal/dual/unknown/pos/neg/end): pos
positive examples: m mod 2 = 0 /\ 0 > m - n /\ 1 > m
action (primal/dual/unknown/pos/neg/end): dual
true
maximality is guaranteed
```

Here, the `dual` action lets MuVal infer a precondition under which the query does not hold, but note that MuVal does not necessarily return the *weakest* precondition. Before performing the `dual` action, hints about an input range that should be included in the weakest precondition are provided through the `pos` action. By repeating sets of `pos` and `dual` actions, it is finally proved that there is no input that satisfies the given $`\mu`$CLP query.

#### MuStrat

```bash
./_build/default/main.exe -c ./config/solver/dbg_mustrat.json -p muclp ./benchmarks/muCLP/popl2023mod/sas2019_ctl1.hes
```

### QFL

MuVal<sup>QFL</sup> checks QFL formulas. Input: a `.qhes` file, `-p qfl`. The default configuration solves the
template constraints with CoAR's own encoder of polynomial quantified entailments (Farkas' lemma and Handelman's
representation, then Putinar's sum-of-squares multipliers, solved by Z3, every certificate checked), then with PCSat; PolyQEnt is optional. To run the
configurations that name it (`*_polyqent_*`), which serve as a baseline and to cross-check answers, build `PolyQEnt`
and place it to run as `./polyqent/PolyQEnt`.

#### Validity checking

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval_qfl_polyqent_deg3.json -p qfl ./benchmarks/QFL/bounds/pldi2026/ert_random_walk_2nd_lb.qhes
```

#### Almost-sure satisfaction and bounds of &omega;-regular properties

```bash
./_build/default/main.exe -c ./config/solver/dbg_muval_qfl_native_deg1.json -p qfl ./benchmarks/QFL/omega_regular/pldi2026/ex3_9_given_inv.qhes
```

An &omega;-regular property is a system `E` with greatest (`=nu`) and least (`=mu`) fixpoint equations whose
values lie in [0, 1]; its questions are bound queries like any other. Almost-sure satisfaction from the call
`F e` is the lower bound `F e >= 1.0 where E`; `F e >= 0.5`, `F e <= 0.1` ask quantitative bounds. The
query's variables are universal: `forall (x : real). x >= 0.0 => F x >= 1.0 where E` asks it from every
state satisfying the precondition, and `forall (x : real). F x >= 1.0 where E` from every state.
Parameters the solver is to choose are existential and come first:
`exists (p1 : real) ... (pn : real) s.t. phi. Q where E`, with `Q` a bound query as above, asks whether
some values of `p1 ... pn` satisfying `phi` make `Q` hold (`s.t. phi` is omitted when they are
unconstrained; see `./benchmarks/QFL/omega_regular/cav2024/Temperature1.qhes`). The answer is `valid`, `invalid`
(the bound's negation was proved) or `unknown`.

#### Upper bound checking of posterior distributions

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p qfl ./benchmarks/QFL/bounds/distribution_bounds/threedim_deg2.qhes
```

#### Exponential certificates and exact values

The default configuration certifies a bound with polynomial templates. `muval_qfl_native_deg1_exptempl.json` (and
`portfolio_muval_qfl_native_deg1_exptempl_muval.json`, which falls back to MuVal with PCSat) first tries, on a bound
query of a least-fixpoint system, two routes whose certificates are checked in exact rational arithmetic. When the
states reachable from the query close in a finite set (at most 20000 states), it solves the least fixpoint there
by rational elimination and decides the query by one comparison with the bound, a threshold equal to the exact value
included. Otherwise an upper bound is certified by a pre-fixpoint of the form `u * t1^x1 * ... * tn^xn` per equation
(the template family of Wang, Sun, Fu, Chatterjee and Goharshady, PLDI 2021, Section 5.2), extended to a polynomial times an
exponential, and a lower bound by a post-fixpoint with an affine ranking supermartingale (Kura, Unno and Tsukada,
PLDI 2026). The values of such programs are exponential in a counter, or rational or irrational numbers, which a
polynomial template does not reach (`benchmarks/QFL/bounds/finite_table/`,
`benchmarks/QFL/bounds/non_polynomial_certificates/`, `benchmarks/pGCL/bounds/exponential_walks/`, the expected answer
in each name):

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1_exptempl.json -p qfl ./benchmarks/QFL/bounds/finite_table/four_cards_draws_multiple_of_four_lower_at_value_valid.qhes
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1_exptempl.json -p pgcl ./benchmarks/pGCL/bounds/exponential_walks/reset_walk_hit_one_from_2_upper_53_hundredths_valid.pgcl
```

#### Vectors of queries

A `.qhes` query's bound, and an equation's body, may be a vector `[e1; ...; en]`, and a pGCL program writes one as
`(e1, ..., en)` in the post-expectation and the bound; the elements may be vectors in turn. The problem stands for one
bound query per index (`F 1.0 <= [[1.0; 2.0; 3.0]; [2.0; 3.0]]` is five), solved in index order over the same system;
two vectors in the same place must have the same length, and a vector inside a condition is refused. The printer
(`-c config/solver/printer.json`) writes the vector form back.

```bash
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p qfl ./benchmarks/QFL/bounds/simple/two_queries_nested_bound_list_valid.qhes
./_build/default/main.exe -c ./config/solver/muval_qfl_native_deg1.json -p pgcl ./benchmarks/pGCL/bounds/pareto_caching/MultiplePostConditions/simpleLoop_maxub.pgcl
```

#### Stochastic Horn clauses with MuCyc

MuCyc decides a bound on the least solution of a system of stochastic Horn clauses: recursive real-valued
functions in `[0, 1]` whose bodies are built from constants, `if`, sums, the supremum over an adversarial
choice and the expectation over a random draw. Two binders extend `.qhes` for it:
`sup w. F` is the supremum of `F` over all reals `w` (write a domain as `if D then F else 0.0`), and
`rnd z in [a, b] ~ p. F` is the expectation of `F` for `z` drawn with density `p` (a polynomial in `z`) on
`[a, b]`; `rnd z in [a, b]. F` is the uniform draw. The query `P e <= c` asks whether the least solution
stays below `c` at `e`. The solver is a property-directed search over exact upper bounds, computed with
CoAR's own cylindrical algebraic decomposition, and refutes a bound with a witness. It answers `valid`
(the bound holds), `invalid` (it fails) or `unknown`; MuVal refuses the two binders.

```bash
./_build/default/main.exe -c ./config/solver/mucyc_stochastic_horn.json -p qfl ./benchmarks/QFL/bounds/exact_values/quarter_shifts_below_sixteenth_invalid.qhes
# invalid
./_build/default/main.exe -c ./config/solver/mucyc_stochastic_horn.json -p qfl ./benchmarks/QFL/bounds/exact_values/polynomial_density_three_quarters_valid.qhes
# valid
```

`benchmarks/QFL/bounds/exact_values/` has the examples, each with its exact value derived in its header and the
expected answer in its name. The interpolation used to generalize bounds is chosen by
`stochastic_horn_interpolant`. The default, `mucyc_stochastic_horn.json`, alternates three searches -- the strongest
interpolant, the weakest, and MathSAT's -- and takes the first answer; MathSAT is an external program (`./mathsat` or
`mathsat` on the PATH), and without it the third search uses the strongest interpolant. Single leaves:
`mucyc_stochastic_horn_strongest.json`, `_weakest`, `_dropped`, `_portfolio` (strongest and weakest only), `_cvc5`,
`_yices` and `_mathsat` (the last three call the external solver, which must be installed). `mucyc_qfl_bounded_eval.json` only refutes, by unrolling the clauses to a bounded depth.

### HFL and QHFL

Validity checking with MuVal<sup>HFL</sup> (`-p hfl`) and MuVal<sup>QHFL</sup> (`-p qhfl`), both by
RCaml's refinement type inference.

`-p hfl` reads a higher-order fixpoint formula over the integers: a hierarchical equation system
(`%HES`) in a `.in` or `.hfl` file, in the dialects of ReTHFL, HFLMC2 and MuHFL (the configuration
field `dialect` restricts it to one), or its OCaml representation in a `.ml` file with
`[@@@mode "hfl_prop_as_bool"]`. The answer is `valid`, `invalid` or `unknown`, followed by the
iteration count. A system that mixes greatest and least fixpoints is refused.
`benchmarks/HFL/simple/` has an input per case, with the expected answer in its name.

```bash
./_build/default/main.exe -c ./config/solver/muval_hfl.json -p hfl ./benchmarks/HFL/simple/sum_valid.in
```

`muval_hfl.json` is also what `-p hfl` runs without `-c`. A system of order 1 is a muCLP problem: `muval_hfl.json`
hands it to MuVal with `muval.json`'s configuration (its `order1_backend` field, which names a MuVal configuration
file), and a system of higher order goes to RCaml's typing. A MuVal configuration on its own
(`-c ./config/solver/muval.json -p hfl`) solves an order-1 system the same way and refuses a higher order.

`-p qhfl` reads a quantitative HFL problem, which has no text syntax of its own: an OCaml program in
one of RCaml's expectation modes (`[@@@mode "hfl_prop_as_expectation"]`, for instance) whose
`[@@@assert]`s bound its top-level names. Each assertion is answered on a line of its own, `valid`
when the typing proves the bound and `unknown` otherwise; a file without an expectation mode is
refused. The benchmarks of the ICFP 2024 paper are such programs:

```bash
./_build/default/main.exe -c ./config/solver/muval_qhfl.json -p qhfl ./benchmarks/QHFL/icfp24/coin_flip_unif.ml
```

## SMT

### Quantified SMT

A quantified SMT formula. Input: a `.smt2` file, `-p smt`. A prefix may quantify over Bool, Int,
Real or bit-vectors; Bool combines with any one of the other three, but those three do not combine
with each other.

#### MuCyc

```bash
./_build/default/main.exe -c ./config/solver/mucyc_qsat_deepest_own_projected_repeatedly_reset.json -p smt ./benchmarks/QSMT/max.smt2
```

#### MuStrat

```bash
./_build/default/main.exe -c ./config/solver/mustrat.json -p smt ./benchmarks/QSMT/max.smt2
```

#### Z3

```bash
./_build/default/main.exe -c ./config/solver/z3_smt.json -p smt ./benchmarks/QSMT/max.smt2
# sat
```

#### Bit-vectors

`benchmarks/QSMT/BV/` holds the bit-vector examples, with the expected answer in each file name.

```bash
./_build/default/main.exe -c ./config/solver/mucyc.json -p smt ./benchmarks/QSMT/BV/bv_add_inverse_sat.smt2
```

### Stochastic SMT with MuCyc

```bash
./_build/default/main.exe -c ./config/solver/mucyc.json -p smt ./benchmarks/SSMT/LRA/simple/constant_three_fifths_sat.smt2
# sat
```

A stochastic SMT problem is a formula with `(random …)` quantifiers, and the question is whether its probability
exceeds a threshold, one half unless the file states another with `(set-info :threshold q)`, `q` a rational in [0, 1]
written `3/10`, `0.3` or `(/ 3 10)` (anything else is refused). MuCyc answers it by the exact elimination of the
SAT 2026 stochastic-SMT paper (innermost quantifier first, by cylindrical algebraic decomposition; any prefix of real
quantifiers, polynomial arithmetic, uniform draws whose bounds may depend on earlier variables): `sat` only when the
probability is strictly greater than the threshold, `unsat` when it is at most the threshold, and `unknown`, with the
reason on stderr, where the elimination declines or the problem draws an integer. Only MuCyc reads the threshold.
`mucyc_ssmt_cad.json` selects the same engine explicitly; `mucyc_ssmt_cad_value.json` prints the exact probability
instead of a verdict, as a rational or as an algebraic number (its minimal polynomial and an isolating interval):

```bash
./_build/default/main.exe -c ./config/solver/mucyc_ssmt_cad.json -p smt ./benchmarks/SSMT/LRA/simple/lsju26_example8_threshold_0_66_sat.smt2
# sat
./_build/default/main.exe -c ./config/solver/mucyc_ssmt_cad_value.json -p smt ./benchmarks/SSMT/LRA/simple/lsju26_example8_threshold_0_66_sat.smt2
# value,2/3
./_build/default/main.exe -c ./config/solver/mucyc.json -p smt ./benchmarks/SSMT/LRA/simple/threshold_below_two_fifths_sat.smt2
# sat
```

The benchmarks of the SAT 2026 stochastic-SMT paper are listed in `benchmarks/SSMT/SAT2026.tsv`;
`script/run_corpus.sh ssmt sat2026_mucyc_300` runs exactly that set.

## Higher-order model checking and Boolean satisfiability

### Higher-order model checking

Input: a `.hrs` or `.hors` file, `-p homc`. Two external checkers of higher-order recursion schemes
(HORS) are wrapped, TRecS and HorSat2; an `.hmtt`/`.ehmtt` program is not a HORS problem, and both
refuse it, naming EffCaml's configuration for it ([above](#tree-processing-programs-with-effcaml)).
A file specifies its property in one of two automaton dialects, told apart by the automaton section
at its end: a trivial tree automaton (`%BEGINA`), which TRecS reads natively, or an alternating one
(`%BEGINR` together with `%BEGINATA`), which HorSat2 reads natively. Either checker accepts either
dialect, within its input class: the wrapper translates the other one exactly (a trivial automaton,
finite data included, into an alternating one for HorSat2; an alternating one into a trivial one for
TRecS, refusing a transition whose disjunct puts two states on one child). TRecS's input class is a
**deterministic** trivial automaton (its documentation says so, and its counterexample search follows
only the first transition of each state and terminal), so a trivial automaton with two transitions for
one state and terminal -- given, or produced by the translation from a disjunction -- is refused under
TRecS with that pair named; HorSat2 takes it. HorSat2 likewise reads only the first `%BEGINATA` rule
for a state and terminal, so several rules for one pair are joined into one disjunction, which means
the same, before it sees them. `effcaml.json` and `effcaml_trecs.json` take a HORS problem too and
hand it to HorSat2 and TRecS respectively.
Build `trecs` or `horsat2` and place it in the current directory.

An alternating automaton (`%BEGINR` + `%BEGINATA`), with HorSat2:

```bash
./_build/default/main.exe -c ./config/solver/horsat2.json -p homc ./benchmarks/HORS/simple/loop_br_ata_sat.hors
```

A trivial one (`%BEGINA`), with TRecS (or with HorSat2, after the translation):

```bash
./_build/default/main.exe -c ./config/solver/trecs.json -p homc ./benchmarks/HORS/simple/loop_br_sat.hors
# sat
```

`horsat2_ce.json` has HorSat2 print its counterexample (its `-noce` flag off).

### SAT, QSAT, DQSAT and HOSAT with HOMCSat

HOMCSat reduces Boolean satisfiability to higher-order model checking. Input: a `.dimacs`,
`.qdimacs`, `.dqdimacs` or `.hosat` file, `-p sat`, `qsat`, `dqsat` or `hosat`. Build `horsat2` and
place it in the current directory.

```bash
./_build/default/main.exe -c ./config/solver/dbg_homcsat.json -p sat ./benchmarks/SAT/easy2.dimacs
./_build/default/main.exe -c ./config/solver/dbg_homcsat.json -p qsat ./benchmarks/QSAT/test.qdimacs
./_build/default/main.exe -c ./config/solver/dbg_homcsat.json -p dqsat ./benchmarks/QSAT/test.qdimacs
./_build/default/main.exe -c ./config/solver/dbg_homcsat.json -p dqsat ./benchmarks/QSAT/test.dqdimacs
./_build/default/main.exe -c ./config/solver/dbg_homcsat.json -p hosat ./benchmarks/HOSAT/AAAI2025/f_h-neq-g_h_ord3.hosat
# sat
```

The larger inputs under `benchmarks/HOSAT/AAAI2025/` take minutes: `cps-arity1_ord3.hosat` answers `sat`
in about 100 to 170 s.

For plain SAT the Z3 and MiniSat backends are wrapped as well:

```bash
./_build/default/main.exe -c ./config/solver/z3_sat.json -p sat ./benchmarks/SAT/easy2.dimacs
# sat
./_build/default/main.exe -c ./config/solver/minisat.json -p sat ./benchmarks/SAT/easy2.dimacs
# sat
```

## Printing a problem instead of solving it

The `Printer` backend reads an input as any other backend would and prints the problem instead of
solving it. `printer_smt2.json` prints constraint problems as SMT-LIB2 (CHC with the extensions
above), `printer.json` in the tool's own notation, both as read, with no preprocessing;
`printer_smt2_pp.json` and `printer_pp.json` first apply the constraint solver's default
preprocessing, which shows what a solver is actually given; a transition system is printed as
the fixpoint-logic formula it is reduced to (the Printer's `lts_format` at its default, `MuCLP`; at
`QFL`, a transition system with a `BUCHI` condition is printed as the probabilistic QFL problem of visiting its
`BUCHI` locations infinitely often with probability 1, under the noise `printer_lts_qfl_plain.json`, `_loop` and
`_assign` name), a pGCL or SGCL program as the QFL problem it is
reduced to (in the `.qhes` syntax of `-p qfl`), and a SAT instance as the higher-order model checking
problem HOMCSat solves. An HFL input (`-p hfl`) is printed as an HES (`printer.json`,
`printer_hfl_rethfl.json`), as its OCaml representation (`printer_hfl_ocaml.json`) or, at order 1,
as a muCLP (`printer_hfl_muclp.json`).
A muCLP query (`-p muclp`) is printed as itself by default; the Printer's `muclp_format` prints instead
the predicate constraint problem MuVal's reduction gives its primal or dual side (`PfwCSP_primal`,
`PfwCSP_dual`, with the MuVal configuration `muval_config` names), or, for a query of one fixpoint kind, an
ECHC or a UCHC system (`ECHC`, `UCHC`), whose first line says which verdict of the query its `sat` stands for
(a query outside those formats' syntax is refused with the reason). With the Printer's `pcsp_format` at `Uchc_as_muclp`
(`printer_uchc_muclp.json`), a universally quantified Horn system read from SMT-LIB is printed as the muCLP problem
whose query is valid exactly when the system is satisfiable.

```bash
./_build/default/main.exe -c ./config/solver/printer_smt2.json -p chc ./benchmarks/CHC/simple/sum.smt2
./_build/default/main.exe -c ./config/solver/printer.json -p ltsterm ./benchmarks/LTS/termination/simple/test.t2
```

## Artifacts

The directories below under `artifacts/` each hold the artifact-evaluation instructions
(and usually a Dockerfile) of one paper. They build the current source, so a result may differ
from the archived artifact named in each README:

| directory | paper |
| --- | --- |
| `artifacts/cav21ae_dt/` | Decision Tree Learning in CEGIS-Based Termination Analysis (CAV 2021) |
| `artifacts/cav21ae_rel/` | Constraint-based Relational Verification (CAV 2021) |
| `artifacts/popl24ae/` | Answer Refinement Modification: Refinement Type System for Algebraic Effects and Handlers (POPL 2024) |
| `artifacts/icfp24ae/` | Automated Verification of Higher-Order Probabilistic Programs via a Dependent Refinement Type System (ICFP 2024) |
| `artifacts/oopsla25ae/` | On Higher-Order Model Checking of Effectful Answer-Type-Polymorphic Programs (OOPSLA 2025) |
| `artifacts/cav26ae/` | Lagrangian-Based Duality for Quantified SMT Algorithms (CAV 2026) |
| `artifacts/pldi26ae_lower/` | Supermartingales for Unique Fixed Points: A Unified Approach to Lower Bound Verification (PLDI 2026) |
| `artifacts/pldi26ae_omega/` | A Hierarchy of Supermartingales for ω-Regular Verification (PLDI 2026) |
| `artifacts/popl27ae/` | Solving First-Order Fixed-Point Logics via a Least-to-Greatest Transformation Based on Game Semantics (POPL 2027) |

## References

### RCaml

1. Satoshi Kura, Marco Gaboardi, Taro Sekiyama, and Hiroshi Unno. A Category-Theoretic Framework for Dependent Effect Systems. ESOP 2026. DOI: [10.1007/978-3-032-22720-1_15](https://doi.org/10.1007/978-3-032-22720-1_15)

1. Taro Sekiyama and Hiroshi Unno. Algebraic Temporal Effects: Temporal Verification of Recursively Typed Higher-Order Programs. POPL 2025. DOI: [10.1145/3704914](https://doi.org/10.1145/3704914)

1. Fuga Kawamata, Hiroshi Unno, Taro Sekiyama, and Tachio Terauchi. Answer Refinement Modification: Refinement Type System for Algebraic Effects and Handlers. POPL 2024. DOI: [10.1145/3633280](https://doi.org/10.1145/3633280)

1. Taro Sekiyama and Hiroshi Unno. Temporal Verification with Answer-Effect Modification. POPL 2023. DOI: [10.1145/3571264](https://doi.org/10.1145/3571264)

1. Yoji Nanjo, Hiroshi Unno, Eric Koskinen, and Tachio Terauchi. A Fixpoint Logic and Dependent Effects for Temporal Property Verification. LICS 2018. DOI: [10.1145/3209108.3209204](https://doi.org/10.1145/3209108.3209204)

1. Hiroshi Unno, Yuki Satake, and Tachio Terauchi. Relatively Complete Refinement Type System for Verification of Higher-Order Non-deterministic Programs. POPL 2018. DOI: [10.1145/3158100](https://doi.org/10.1145/3158100)

1. Kodai Hashimoto and Hiroshi Unno. Refinement Type Inference via Horn Constraint Optimization. SAS 2015. DOI: [10.1007/978-3-662-48288-9_12](https://doi.org/10.1007/978-3-662-48288-9_12)

1. Hiroshi Unno, Tachio Terauchi, and Naoki Kobayashi. Automating Relatively Complete Verification of Higher-Order Functional Programs. POPL 2013. DOI: [10.1145/2429069.2429081](https://doi.org/10.1145/2429069.2429081)

1. Hiroshi Unno and Naoki Kobayashi. Dependent Type Inference with Interpolants. PPDP 2009. DOI: [10.1145/1599410.1599445](https://doi.org/10.1145/1599410.1599445)

1. Hiroshi Unno and Naoki Kobayashi. On-Demand Refinement of Dependent Types. FLOPS 2008. DOI: [10.1007/978-3-540-78969-7_8](https://doi.org/10.1007/978-3-540-78969-7_8)

### EffCaml

1. Taro Sekiyama, Ugo Dal Lago, and Hiroshi Unno. On Higher-Order Model Checking of Effectful Answer-Type-Polymorphic Programs. OOPSLA 2025. DOI: [10.1145/3763184](https://doi.org/10.1145/3763184)

1. Taro Sekiyama and Hiroshi Unno. Higher-Order Model Checking of Effect-Handling Programs with Answer-Type Modification. OOPSLA 2024. DOI: [10.1145/3689805](https://doi.org/10.1145/3689805)

1. Hiroshi Unno, Naoshi Tabuchi, and Naoki Kobayashi. Verification of Tree-Processing Programs via Higher-Order Model Checking. APLAS 2010. DOI: [10.1007/978-3-642-17164-2_22](https://doi.org/10.1007/978-3-642-17164-2_22)

1. Naoki Kobayashi, Naoshi Tabuchi, and Hiroshi Unno. Higher-Order Multi-Parameter Tree Transducers and Recursion Schemes for Program Verification. POPL 2010. DOI: [10.1145/1706299.1706355](https://doi.org/10.1145/1706299.1706355)

### Thrust

1. Hiromi Ogawa, Taro Sekiyama, and Hiroshi Unno. Thrust: A Prophecy-based Refinement Type System for Rust. PLDI 2025. DOI: [10.1145/3729333](https://doi.org/10.1145/3729333)

### Athena

1. Negar Fathi, Hiroshi Unno, Tachio Terauchi, and Rahul Purandare. Sound Termination and Non-Termination Analysis of C Programs with Bit-Precise Bounded Semantics and Advanced Constructs. FSE 2026. DOI: [10.1145/3808205](https://doi.org/10.1145/3808205)

### PCSat & OptPCSat

1. Yu Gu, Takeshi Tsukada, and Hiroshi Unno. Optimal CHC Solving via Termination Proofs. POPL 2023. DOI: [10.1145/3571214](https://doi.org/10.1145/3571214)

1. Hiroshi Unno, Tachio Terauchi, and Eric Koskinen. Constraint-based Relational Verification. CAV 2021. DOI: [10.1007/978-3-030-81685-8_35](https://doi.org/10.1007/978-3-030-81685-8_35)

1. Yuki Satake, Hiroshi Unno, and Hinata Yanagi. Probabilistic Inference for Predicate Constraint Satisfaction. AAAI 2020. DOI: [10.1609/aaai.v34i02.5526](https://doi.org/10.1609/aaai.v34i02.5526)

### MuVal

1. Satoshi Kura and Hiroshi Unno. Solving First-Order Fixed-Point Logics via a Least-to-Greatest Transformation Based on Game Semantics. POPL 2027. DOI: [10.1145/3871771](https://doi.org/10.1145/3871771)

1. Hiroshi Unno, Tachio Terauchi, Yu Gu, and Eric Koskinen. Modular Primal-Dual Fixpoint Logic Solving for Temporal Verification. POPL 2023. DOI: [10.1145/3571265](https://doi.org/10.1145/3571265)

1. Satoshi Kura, Hiroshi Unno, and Ichiro Hasuo. Decision Tree Learning in CEGIS-Based Termination Analysis. CAV 2021. DOI: [10.1007/978-3-030-81688-9_4](https://doi.org/10.1007/978-3-030-81688-9_4)

### MuVal<sup>QFL</sup>

1. Kazuki Watanabe and Hiroshi Unno. Automated Safety Verification of Posterior Distributions of Probabilistic Programs. IJCAI 2026. DOI: [10.24963/ijcai.2026/91](https://doi.org/10.24963/ijcai.2026/91)

1. Satoshi Kura and Hiroshi Unno. A Hierarchy of Supermartingales for &omega;-Regular Verification. PLDI 2026. DOI: [10.1145/3808257](https://doi.org/10.1145/3808257)

1. Satoshi Kura, Hiroshi Unno, and Takeshi Tsukada. Supermartingales for Unique Fixed Points: A Unified Approach to Lower Bound Verification. PLDI 2026. DOI: [10.1145/3808348](https://doi.org/10.1145/3808348)

### MuVal<sup>HFL</sup> & MuVal<sup>QHFL</sup>

1. Kazuki Watanabe, Mayuko Kori, Taro Sekiyama, Satoshi Kura, and Hiroshi Unno. A Denotational Product Construction for Temporal Verification of Effectful Higher-Order Programs. 2026. arXiv: [2510.11320](https://arxiv.org/abs/2510.11320)

1. Satoshi Kura and Hiroshi Unno. Automated Verification of Higher-Order Probabilistic Programs via a Dependent Refinement Type System. ICFP 2024. DOI: [10.1145/3674662](https://doi.org/10.1145/3674662)

### MuCyc

1. Jung-Cheng Lin, Chia-Hsuan Su, Jie-Hong R. Jiang, and Hiroshi Unno. Exact Symbolic Reasoning for Nonlinear Stochastic SMT via Cylindrical Algebraic Decomposition. SAT 2026. DOI: [10.4230/LIPIcs.SAT.2026.24](https://doi.org/10.4230/LIPIcs.SAT.2026.24)

1. Ivana Bocevska, Takeshi Tsukada, Hiroshi Unno, Oded Padon, and Sharon Shoham. Lagrangian-Based Duality for Quantified SMT Algorithms. CAV 2026. DOI: [10.1007/978-3-032-32526-6_4](https://doi.org/10.1007/978-3-032-32526-6_4)

1. Takeshi Tsukada and Hiroshi Unno. Inductive Approach to Spacer. PLDI 2024. DOI: [10.1145/3656457](https://doi.org/10.1145/3656457)

1. Takeshi Tsukada and Hiroshi Unno. Software Model-Checking as Cyclic-Proof Search. POPL 2022. DOI: [10.1145/3498725](https://doi.org/10.1145/3498725)

1. Hiroshi Unno, Sho Torii, and Hiroki Sakamoto. Automating Induction for Solving Horn Clauses. CAV 2017. DOI: [10.1007/978-3-319-63390-9_30](https://doi.org/10.1007/978-3-319-63390-9_30)

### MuStrat

1. Takeshi Tsukada, Hiroshi Unno, Oded Padon, and Sharon Shoham. A Primal-Dual Perspective on Program Verification Algorithms. POPL 2025. DOI: [10.1145/3704904](https://doi.org/10.1145/3704904)

### HOMCSat

1. Hiroshi Unno, Takeshi Tsukada, and Jie-Hong Roland Jiang. Solving Higher-Order Quantified Boolean Satisfiability via Higher-Order Model Checking. AAAI 2025. DOI: [10.1609/aaai.v39i11.33237](https://doi.org/10.1609/aaai.v39i11.33237)

## Acknowledgements

We thank Ziteng Wang for contributing the Docker build workflow. We also thank Hiroyuki Katsura, Philippe Heim, Ehsan Goharshady, Elaine Li, Benedikt Maderbacher, Alvin George, and Moritz Leven Rosarius for reporting bugs in PCSat and MuVal. We are also grateful to the organizer of termCOMP 2023, Akihisa Yamada, and participants Florian Frohn and Nils Lommen, as thanks to them, we were able to identify a bug in MuVal. We further thank Florian Frohn, as the organizer of termCOMP 2025, for valuable feedback that helped improve the robustness of MuVal's C program (non-)termination verification. We also thank the artifact evaluation committees of POPL, PLDI, CAV, OOPSLA, and ICFP for their valuable feedback.
