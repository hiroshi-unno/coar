#!/bin/bash
# Fetch, or build from a submodule, the benchmark corpora this repository uses but does not ship.
#
# A corpus that exists elsewhere is not redistributed here: it is either a git submodule pinned at
# a commit, or it is fetched by this script from a pinned archive with a checksum.  Some corpora
# are read by scripts and configurations at a path of this tree's own (a directory per expected
# verdict, a split for training, a fixed file name), so this script also *materialises* them:
# it places the upstream files at those paths, as a copy or a symbolic link, and applies the small
# local patch a corpus needs.  Each such corpus has a manifest, script/fetch/<name>.manifest, one
# line per file:
#
#   source <TAB> destination <TAB> sha256
#
# where the source is a path inside the archive or the submodule ('-' when unpacking the archive
# already puts the file at its destination; <commit>:<path> for a corpus read blob by blob from git; a path relative to the entry's URL for one downloaded file by file), the destination is a path from the repository root,
# and the sha256 is that of the file this script must produce.  Every file is checked against it
# after placing, so a moved upstream, a changed archive or a submodule at another commit is
# reported rather than silently measured.  Destinations are in .gitignore.
#
# A corpus whose files this repository patched, or whose file names state a verdict that is wrong
# for the program, has a note script/fetch/<name>.notes.md, which is copied to DEST/NOTES.md: the
# corpus is untracked, so the note has to arrive with it to survive a re-fetch.  It is this
# repository's own file, so it is also installed (or refreshed) in a corpus that is already
# present, and the manifest check does not count it as an extra file.
#
# A corpus may also have script/fetch/<name>.aliases, one line per file:
#
#   source <TAB> alias <TAB> sha256
#
# naming a placed file (a manifest destination) that this repository also uses under a name of its own, a
# reproducer named for what it tests.  Each alias is a copy of its source, made after the corpus is placed (and
# when it is already present), checked against its sha256 and listed in .gitignore, so that the tree does not
# carry a second copy of a file the corpus already holds.
#
#   script/fetch_benchmarks.sh                    list what there is and whether it is present
#   script/fetch_benchmarks.sh QF_UF tacas2014    fetch those
#   script/fetch_benchmarks.sh smtlib             every SMT-LIB logic listed below
#   script/fetch_benchmarks.sh materialised       every corpus that has a manifest
#   script/fetch_benchmarks.sh --verify NAME ...  check a present corpus against its manifest
#
# Run it from the repository root.  Nothing is ever overwritten: a target that already has
# files is left alone and reported, so re-running the script is safe.  A corpus built from a
# submodule checks the submodule out first (git submodule update --init, which needs the network
# unless the submodule's store is already in .git/modules).
#
# A generated corpus (KIND=generate) is looked up first in the local generation cache of script/gen_cache.py
# (untracked, one per machine: $COAR_GEN_CACHE, else ~/.cache/coar/gen_cache; COAR_GEN_CACHE=off turns it off), under
# the key of everything gen_inputs lists: the generator and every script or configuration it names (transitively),
# each word of its arguments that is a file, a directory or a fetch entry (by content, or by the entry's pins), the
# submodule's gitlink, every file script/fetch/NAME.* other than the manifest, notes and aliases (a pin or source list
# whose name a generator builds from a variable), main.exe's content when a generator names it, and the checkout's
# tree and diff when a generator runs Docker.  A hit copies the earlier output instead of running the generator; it is
# then checked, against its manifest, or for a corpus without one by the generator's own check against its pin
# (GEN_CHECK_ONLY=1, where the generator has that mode), and a hit that fails is removed, generated afresh and its
# cache entry replaced.  A generation that passed the manifest check fills the cache.  An external tool that the
# generator does not pin in its own text is not in the key, so for a corpus without a manifest or a pin check, a tool
# upgrade needs COAR_GEN_CACHE=off (or the entry removed from the cache) to be seen.
#
# WHY THE SMT-LIB LOGICS ARE HERE.  They were nine git submodules of
# clc-gitlab.cs.uiowa.edu:2443 from 2020 until 2026-09-14.  None was ever checked out, the port
# stopped answering, and SMT-LIB itself moved: smt-lib.org now names Zenodo (releases from 2023
# on) and StarExec (2013-2023) as the distribution channels and does not mention that GitLab.
# The Zenodo releases are published per logic, as <LOGIC>.tar.zst inside one record.  A record id
# pins better than the submodules did: a Zenodo record is immutable, where those repositories
# were force-pushed on each release.
#
# NOT HERE, ON PURPOSE: benchmarks/SMT/QF_CDT.  That logic no longer exists in SMT-LIB -- it is
# absent from the 2023, 2024 and 2025 releases, and its file names have no overlap with QF_DT,
# so it was not folded into that either.  The copy in this tree is tracked and stays tracked;
# there is nothing left to fetch it from.

set -u

# SMT-LIB release 2025 (non-incremental).  Its files are <LOGIC>.tar.zst, unpacking as
# non-incremental/<LOGIC>/<family>/..., which is why the untar strips two components: the
# convention in this tree is that benchmarks/SMT/<LOGIC>/ holds the families directly.
# Overridable for the QF_* logics, because a record is a *release*: SMTLIB_RECORD=11061097 fetches
# the 2024 one.  The two quantified logics below are pinned to 15493090 instead, since their
# manifests record that release's files.
# Zenodo answers 504 on a record whose files are momentarily unavailable, and it does so for
# minutes at a time -- the retries below are for that, and a persistent 504 means try later or
# pin an earlier release, not that the name or the URL is wrong.
SMTLIB_RECORD=${SMTLIB_RECORD:-15493090}
SMTLIB_LOGICS="QF_ALIA QF_DT QF_LIA QF_LIRA QF_LRA QF_NIA QF_NIRA QF_NRA QF_UF"
MATERIALISED="qsmt-lra qsmt-lia qsmt-cav24 pcsat-rl sygus-compare tacas2014 cav2018term fse2022 adtrem-ijcar20 cav2015ltl rethfl-ack ltlverp freqhorn anant-dynamite recheck-tacas26 sar-oopsla25 cegispro2-tacas23 caesar-pgcl lazylexrsm takisaka-toplas21 jacm2017 popl2024 heim-thesis rethfl-inputs hflmc2-inputs muhfl-inputs hornspec-pldi2021 fjmc-esop2013 muhorsar-lics2015 acn-popl18 mufolder-tacas20 mufu-inputs"
MANIFESTS=script/fetch
# The directories of the sv-comp submodule (sv-benchmarks) that its entries read.  A full checkout of that repository
# does not fit a 22 GB disk (2026-11-22), so when the submodule is not checked out yet those entries fetch only the
# pinned commit, blob-less, and check out these paths (a few hundred MB); one list for all of them, so that whichever
# entry checks the submodule out first leaves what the others read.
SVCOMP_SPARSE="/c/termination-*/ /c/eca-rers2018/"

# Sets DEST, URL (or SUB), KIND, NOTE and, where it is pinned, SHA256 (of the downloaded archive),
# RANGE (the byte range of URL that is the archive, when it is one member of a larger one), COMMIT and SPARSE (of a git source read without a submodule; for KIND git_blobs, COMMIT may list several), MANIFEST and PATCH, and for a generated corpus
# GEN, the script that writes DEST (called with GENARGS before DEST when one generator serves several entries).
# BESIDE, a glob, marks a corpus whose files sit beside tracked ones in DEST (see present and verify_manifest).
entry() {
  DEST=""; URL=""; SUB=""; KIND=""; NOTE=""; SHA256=""; RANGE=""; COMMIT=""; SPARSE=""; MANIFEST=""; PATCH=""; MD5=""; SIZE=""; GEN=""; GENARGS=""; LOCAL_ZIP=""; BESIDE=""
  DSPREFIX=""; DSTAKE=""; DSGZIP=""; SUBSPARSE=""
  case $1 in
  QF_*)
    DEST="benchmarks/SMT/$1"
    URL="https://zenodo.org/api/records/$SMTLIB_RECORD/files/$1.tar.zst/content"
    KIND=tar_zst_strip2
    NOTE="SMT-LIB release 2025 (non-incremental), Zenodo record $SMTLIB_RECORD"
    # The archives of the default record are pinned by checksum (read on 2026-11-22 from the record's files); another
    # record (SMTLIB_RECORD=...) is fetched unchecked.  No per-file manifest: --verify cannot check a placed logic.
    if [ "$SMTLIB_RECORD" = 15493090 ]; then
      case $1 in
      QF_ALIA) SHA256=a66a82150d4506149768fbfaa1b22a31d7ce732f1d584532651b608bcd411b2c ;;
      QF_DT) SHA256=13bf882fceec9979ba4ea80333b994eeff0fcf4e046fb93d7b5d1518e704e4fb ;;
      QF_LIA) SHA256=1dc927e829d8135b012513a9b28260079a013ac306b35e3b469640972ad0b4c1 ;;
      QF_LIRA) SHA256=59707435449a5f2ea87d939d4c2b833df3408ce0d31efd43e05a1c8b6234347a ;;
      QF_LRA) SHA256=91a1c814932f18327fd385ccac175ca85fce847c690fdcb4ba02c344096710c6 ;;
      QF_NIA) SHA256=4d40ff1ea0c517db1ed80fb5204109c941924d826c4bc173bedb3946eec5013d ;;
      QF_NIRA) SHA256=70520732b52f4f81a8bd77df5854fc2b72eb74db124cb85fbc764c0d62942b2c ;;
      QF_NRA) SHA256=e3a74ec7507010bde1474eeaecb3890204fead66236c56864c6137617899d23e ;;
      QF_UF) SHA256=c5cec6881390d2bda18482526b84127f5c13cc7881b02944a7ef5dd1525b46ad ;;
      esac
    fi
    ;;
  qsmt-lra | qsmt-lia)
    # The quantified linear real and integer arithmetic logics LRA and LIA, all of each.
    local L; L=$(echo "${1#qsmt-}" | tr a-z A-Z)
    DEST="benchmarks/QSMT/$L"
    URL="https://zenodo.org/api/records/15493090/files/$L.tar.zst/content"
    KIND=tar_zst_strip2
    case $L in
    LRA) SHA256=89f73c32150ccc1fdbda3dcb459e4c687a75bea2a96cb53a6d5f7f9c55c67bae ;;
    LIA) SHA256=4b402d114016530fce7677b7c3f4066b567f3aa0dda4d5bd23e7c7b92545adcb ;;
    esac
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="SMT-LIB release 2025 (non-incremental) $L, Zenodo record 15493090"
    ;;
  qsmt-cav24)
    # The quantified linear integer arithmetic benchmarks of Murphy and Kincaid, Quantified Linear Arithmetic
    # Satisfiability via Fine-Grained Strategy Improvement, CAV 2024, that SMT-LIB 2025 does not carry: Simulation
    # (2,060 formulas, weak simulation of two message-passing programs for n steps), Termination (170 sufficient
    # conditions for termination; the paper's 30 polybench ones are not in the artifact) and 191 files of SMT-LIB's
    # LIA family 20190429-UltimateAutomizerSvcomp2019 that later releases dropped.  The artifact is the branch
    # cav2024-artifact of the authors' srk fork, which states no licence, so it is fetched and never shipped.  The
    # expected verdicts, read from the artifact's own result files, are script/fetch/qsmt-cav24.expected.
    DEST="benchmarks/QSMT/cav2024"
    URL="https://github.com/tm507211/srk.git"
    COMMIT=521160295f94b366206325ab36a442ad3ccdb0cc
    SPARSE="/benchmarks/simulation/ /benchmarks/termination/ /benchmarks/smt-comp/LIA/20190429-UltimateAutomizerSvcomp2019/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Murphy-Kincaid CAV 2024 artifact (tm507211/srk cav2024-artifact): Simulation, Termination, old SMT-LIB LIA"
    ;;
  pcsat-rl)
    # PCSat's reinforcement-learning inputs: the 858 invariant-synthesis problems of SyGuS-Comp
    # 2019, each named <family>-<file>, split twice -- learn/test (687/171) and sp0..sp4 for
    # cross-validation.  The learner's configurations glob these directories.
    DEST="benchmarks/SyGuS/pcsat_rl"
    SUB="benchmarks/upstream/sygus-comp"
    KIND=links
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="SyGuS-Comp 2019 Inv_Track from the sygus-comp submodule, as symbolic links"
    ;;
  sygus-compare)
    # 81 of the 92 problems of SyGuS-Comp 2019's Inv_Track family XC, which are Code2Inv's (Si et al., NeurIPS 2018)
    # verification conditions written back into SyGuS with the SSA temporaries as extra invariant arguments: the 92
    # minus the 11 whose Code2Inv CHC file has no program graph.  PCSat's 2021 comparison with Code2Inv ran on them.
    DEST="benchmarks/SyGuS/sygus-comp19-xc-code2inv"
    SUB="benchmarks/upstream/sygus-comp"
    KIND=links
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="81 SyGuS-Comp 2019 Inv_Track problems from the sygus-comp submodule, as symbolic links"
    ;;
  tacas2014)
    # Chen, Cook, Fuhs, Nimkar and O'Hearn, Proving Nontermination via Safety, TACAS 2014: the
    # authors' benchmark archive.  This tree sorts the 492 programs by the paper's status into
    # terminating/, nonterminating/ and unknown/ -- the directory is the expected verdict -- so
    # the manifest maps each archive path to its verdict directory.  The page answers on http only,
    # which is why the archive's checksum is pinned.
    DEST="benchmarks/LTS/termination/tacas2014"
    URL="http://www0.cs.ucl.ac.uk/staff/C.Fuhs/safety-nontermination/test_suite.zip"
    SHA256=496f510db0992707bc4dad8e455b20fbbef45e4630b54cbcb3873a46298dcc23
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="TACAS 2014 nontermination benchmarks (Chen et al.), the authors' test_suite.zip"
    ;;
  recheck-tacas26)
    # Hamana and Emoto, ReCheck (TACAS 2026): the artifact's 16 OCaml programs, each asserting an
    # equation between two pure functional expressions (map-map fusion, append associativity,
    # take of an infinite list, ...), which its authors ran through MoCHi and through RCaml with
    # PCSat and with Spacer.  Only those inputs are placed; the archive also holds ReCheck's own
    # sources, the Timbuk encodings and the other tools' logs.  Zenodo record 17493184, BSD-3-Clause.
    DEST="benchmarks/OCaml/relational/recheck"
    URL="https://zenodo.org/api/records/17493184/files/reck.zip/content"
    SHA256=58fe8570f4e9f370596fa9bec5da679eebdac9183bf91fa2dc7e51ef24e8eccd
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="ReCheck TACAS 2026 artifact's OCaml programs (16), Zenodo record 17493184"
    ;;
  sar-oopsla25)
    # Li, Li, Han, Wang, Fu and He, Structural Abstraction and Refinement for Probabilistic Programs (OOPSLA 2025):
    # the 68 threshold tasks of the artifact, each `{ pre } program { post } beta` in the artifact's own language,
    # asking whether the probability of terminating outside post is at most beta.  Only the tasks are placed; the
    # archive also holds the tool's Java sources and the inputs its authors gave CegisPro2 and PSI.  Zenodo record
    # 15760713, CC-BY-4.0.  script/gen_sar_pgcl.py makes the .pgcl inputs; the paper's results are
    # script/fetch/sar-oopsla25.expected.
    DEST="benchmarks/pGCL/bounds/sar-oopsla25-src"
    URL="https://zenodo.org/api/records/15760713/files/StructuralAbstractionRefinement.zip/content"
    SHA256=34a78d9945358a4394f1ef1a90a8a2a20475baf1cdd3a661af18d05ecc030c61
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="SAR OOPSLA 2025 artifact's threshold tasks (68), Zenodo record 15760713"
    ;;
  cegispro2-tacas23)
    # cegispro2 (Batz, Chen, Junges, Kaminski, Katoen, Matheja, TACAS 2023): its pGCL benchmarks, each with the
    # command lines that state its question in a header comment.  Apache-2.0.  script/gen_mrwth_pgcl.py makes the
    # bound queries (beside Caesar's below).
    DEST="benchmarks/pGCL/bounds/cegispro2-src"
    URL="https://github.com/moves-rwth/cegispro2.git"
    COMMIT=a7d3578fc1cc1de9faface9ff3aaf20fb2f92848
    SPARSE="/cegispro2/benchmarks/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="cegispro2 TACAS 2023 pGCL benchmarks (moves-rwth/cegispro2, pinned commit)"
    ;;
  caesar-pgcl)
    # Caesar (Schroer, Batz, Kaminski, Katoen, Matheja, OOPSLA 2023): the pGCL examples, each with an `// ARGS`
    # line stating its question.  MIT.  script/gen_mrwth_pgcl.py makes the bound queries.
    DEST="benchmarks/pGCL/bounds/caesar-src"
    URL="https://github.com/moves-rwth/caesar.git"
    COMMIT=f76110a3b130a70c4c12e55f27e439b422653408
    SPARSE="/pgcl/examples/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Caesar OOPSLA 2023 pGCL examples (moves-rwth/caesar, pinned commit)"
    ;;
  prodigy-pgf)
    # Prodigy (Klinkenberg et al.): its example programs in the .ppy language, grouped by the question the tool asks
    # (output-distribution equivalence with a loop-free program, posterior inference, invariant and parameter
    # synthesis, independence, two-sided bounds on a probability it computes).  Apache-2.0.  Collected, not
    # translated: no file states a bound for CoAR's pGCL to check.
    DEST="benchmarks/pGCL/bounds/prodigy-src"
    URL="https://github.com/LKlinke/Prodigy.git"
    COMMIT=02dec2d1dcf0fdc9ea82aca93cfaa48f8e846fa7
    SPARSE="/pgfexamples/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Prodigy example programs (LKlinke/Prodigy, pinned commit)"
    ;;
  polar-oopsla22)
    # Polar (Moosbrugger, Stankovic, Bartocci, Kovacs, OOPSLA 2022): its .prob loops, whose question is a moment
    # of a variable after n iterations as a closed form in n.  MIT.  Collected, not translated: no file states a
    # bound for CoAR's pGCL to check.
    DEST="benchmarks/pGCL/bounds/polar-src"
    URL="https://github.com/probing-lab/polar.git"
    COMMIT=603e647c0d0477985eb197304c6f6a9d26e92abe
    SPARSE="/benchmarks/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Polar OOPSLA 2022 benchmarks (probing-lab/polar, pinned commit)"
    ;;
  psi-test)
    # PSI (Gehr, Misailovic, Vechev, CAV 2016): its test programs (.psi, most with an `expected:` comment giving the
    # exact posterior PSI computes) and the data files they read.  Boost Software License 1.0.  Collected, not
    # translated: no file states a bound for CoAR's pGCL to check.
    DEST="benchmarks/pGCL/bounds/psi-src"
    URL="https://github.com/eth-sri/psi.git"
    COMMIT=622f00e63b4cb000ed094a222ddb03c65e9c9470
    SPARSE="/test/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="PSI test programs (eth-sri/psi, pinned commit)"
    ;;
  amber-termination)
    # Amber (Moosbrugger, Bartocci, Katoen, Kovacs, ESOP 2021): its Prob-solvable loops, whose question is AST, PAST
    # or their negation, given by the directory a file is in (tests/test_benchmarks.py asserts the verdicts of
    # tests/benchmarks/).  MIT.  script/gen_probprog_pgcl.py amber turns the AST and PAST files whose updates are
    # discrete and whose variables all start at a constant into `?Ex [1] >= 1` queries.
    DEST="benchmarks/pGCL/bounds/amber-src"
    URL="https://github.com/probing-lab/amber.git"
    COMMIT=5ccd9ad5774b1d5725b2f327d5d0bb248b628aae
    SPARSE="/benchmarks/ /tests/benchmarks/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Amber Prob-solvable loops (probing-lab/amber, pinned commit)"
    ;;
  absynth-pldi18)
    # Absynth (Ngo, Carbonneaux, Hoffmann, PLDI 2018): the 56 .imp programs of its tool archive, whose question is
    # an upper bound on the expected cost (ticks) that the tool infers.  The archive states no licence, so its files
    # are fetched for local use and never committed.  script/gen_probprog_pgcl.py absynth turns the programs whose
    # comment states the expected cost into `?Ert` queries.
    DEST="benchmarks/pGCL/bounds/absynth-src"
    URL="https://channgo2203.github.io/zips/tool_benchmark.zip"
    SHA256=95baa5c41611cd4b7e31db36f1f58018f0074de952a9b81fe660baa4e2fa6f4a
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Absynth PLDI 2018 benchmark programs (tool_benchmark.zip, pinned sha256)"
    ;;
  ecoimp-examples)
    # eco-imp (Avanzini, Moser, Schaper, OOPSLA 2020): its .imp examples (its own, Absynth's set re-encoded as NCH-18/,
    # and two of WFGCQS-19), whose question is an expected-cost upper bound the tool infers; a comment gives at most
    # its asymptotic order.  BSD-3-Clause.  Collected, not translated: no file states a bound for CoAR to check.
    DEST="benchmarks/pGCL/bounds/ecoimp-src"
    URL="https://gitlab.inria.fr/mavanzin/ecoimp.git"
    COMMIT=d445bc87a5d7f35abc21ca2902bd30cb36e2b4d6
    SPARSE="/examples/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="eco-imp examples (gitlab.inria.fr/mavanzin/ecoimp, pinned commit)"
    ;;
  koat-prob-tacas21)
    # KoAT's probabilistic version (Meyer, Hark, Giesl, TACAS 2021): the 75 probabilistic integer programs of its
    # evaluation (46 from Absynth, 29 of its own), each in KoAT's .koat format and in the .imp formats it gave Absynth
    # and eco-imp.  The question is an expected-runtime upper bound the tool infers.  Release v1.1 of
    # aprove-developers/KoAT2-Releases (MIT).  script/gen_probprog_pgcl.py koat asks each program the bounds KoAT and
    # Absynth found for it, as the KoAT tool page records them.
    DEST="benchmarks/pGCL/bounds/koat-prob-src"
    URL="https://github.com/aprove-developers/KoAT2-Releases/releases/download/v1.1/examples.zip"
    SHA256=d1bcc50ddfe5e69c77abfffe104a913c72041369fcb6a99d47bb61cb6f7a0249
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="KoAT TACAS 2021 probabilistic examples (KoAT2-Releases v1.1 examples.zip, pinned sha256)"
    ;;
  gubpi-pldi22)
    # GuBPI (Beutner, Ong, Zaiser, PLDI 2022): its SPCF programs (with PSI copies and expected outputs), whose question
    # is guaranteed lower and upper bounds on a posterior, per interval of a histogram the file configures.  MIT.
    # Collected, not translated: no file states a bound for CoAR to check.
    DEST="benchmarks/pGCL/bounds/gubpi-src"
    URL="https://github.com/gubpi-tool/gubpi.git"
    COMMIT=47e9a21508c96fa55129409384af8571f707ea4d
    SPARSE="/benchmarks/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="GuBPI PLDI 2022 benchmarks (gubpi-tool/gubpi, pinned commit)"
    ;;
  qvbs-dtmc)
    # The DTMC models of the Quantitative Verification Benchmark Set (Hartmanns, Klauck, Parker, Quatmann, Ruijters,
    # TACAS 2019; ahartmanns/qcomp, data under CC-BY 4.0 per its README): the models, property files and index.json
    # (with reference values) of every DTMC family except haddad-monmege, which qvbs-mdp fetches.  Each property asks
    # a value (a probability or an expected reward), with no threshold; script/gen_qvbs_dtmc_qhes.py asks each at its
    # reference value (index.json, Storm's) rounded outwards.
    DEST="benchmarks/QFL/bounds/qvbs-dtmc-src"
    URL="https://github.com/ahartmanns/qcomp.git"
    COMMIT=a96cf379885c0a160a552a8fe0de417e2b55b161
    KIND=git_blobs
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="QVBS DTMC models of ahartmanns/qcomp (CC-BY 4.0), pinned commit"
    ;;
  polyqent-experiments)
    # PolyQEnt (Chatterjee, A. K. Goharshady, E. K. Goharshady, Karrabi, Saadat, Seeliger, Zikelic, ATVA 2025): every
    # file of its experiment set experiments/benchmarks/, the polynomial quantified entailments of its evaluation in its
    # own input language (read by -p pqe), each benchmark in one or more template variants: Termination linear and poly
    # (302 each), RevTerm non-termination all (335) and best_config (103), PolySynth linear and poly (32 each), and the
    # almost-sure termination sets (17).  MIT; fetched, not shipped, as every other party's corpus here.
    DEST="benchmarks/PQE/polyqent-experiments"
    URL="https://github.com/ChatterjeeGroup-ISTA/polyqent.git"
    COMMIT=19417389bd91e5e822c904fbec2a0fc8f97ef427
    SPARSE="/experiments/benchmarks/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="PolyQEnt ATVA 2025 experiment set (ChatterjeeGroup-ISTA/polyqent experiments/benchmarks, MIT), pinned commit"
    ;;
  exist-cav22)
    # Exist (Bao, Trivedi, Pathak, Hsu, Roy, CAV 2022): its 18 loops are Python sampling functions in ex_prog.py, with a
    # configuration file per program naming its probabilities, guard and postexpectation.  The repository states no
    # licence, so the files are fetched for local use and never committed.  script/gen_probprog_pgcl.py exist writes
    # the paper's exact-invariant and sub-invariant questions as pGCL queries.
    DEST="benchmarks/pGCL/bounds/exist-src"
    URL="https://github.com/JialuJialu/Exist.git"
    COMMIT=7823c929a9a673be3916f4ea04c53693129d46ec
    KIND=git_blobs
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Exist CAV 2022 programs (JialuJialu/Exist, pinned commit)"
    ;;
  wang21-pldi21)
    # Wang, Sun, Fu, Chatterjee and Goharshady, Quantitative Analysis of Assertion Violations in Probabilistic Programs
    # (PLDI 2021): the 36 probabilistic transition systems of the replication package (doi:10.1145/3410310; the
    # authors' files MIT, Copyright (c) 2021 Jinyi Wang), which script/gen_wang21_qhes.py translates to stochastic Horn
    # questions.  The ACM Digital Library refuses automated clients and the zip is 8.6 GB (a VM image and a copy of CVX,
    # whose licence forbids redistribution, besides the programs), so the zip is downloaded by hand from the DOI's page
    # and only the listed members are extracted from it; WANG21_ZIP names it when it is not at the default path.
    DEST="benchmarks/QFL/bounds/wang21-src"
    URL="https://dl.acm.org/do/10.1145/3410310/full/"
    LOCAL_ZIP="${WANG21_ZIP:-$HOME/Downloads/pldi21main-p645-p-artifact-accepted.zip}"
    SIZE=8559887668
    KIND=local_zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="PLDI 2021 assertion-violation benchmarks (ACM replication package, zip placed by hand)"
    ;;
  astnar-pldi21)
    # ASTNAR and LowerBound (Beutner, Ong, PLDI 2021): the evaluation's terms of higher-order programs with continuous
    # sampling, listed in two examples.md files with the tools' expected output (AST; lower bounds on the probability of
    # termination).  GPL-3.0.  Collected, not translated: the QHFL statement of the question did not answer its
    # smallest instance.
    DEST="benchmarks/QHFL/astnar-src"
    URL="https://github.com/ravenbeutner/astnar.git"
    COMMIT=85855636e14f701dfc78b1a7aa6ba91d1c18bc99
    KIND=git_blobs
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="ASTNAR PLDI 2021 example terms (ravenbeutner/astnar, pinned commit)"
    ;;
  lazylexrsm)
    # LazyLexRSM (Takisaka, Zhang, Wang, Liu, CAV 2024): the 135 .prob programs whose almost-sure termination the
    # paper's LexRSM variants certify (Agrawal, Chatterjee and Novotny's POPL 2018 set plus two counterexamples).  MIT.
    # script/gen_lexrsm_qhes.py makes the .qhes questions.
    DEST="benchmarks/QFL/termination/lazylexrsm-src"
    URL="https://github.com/A71uuY/LazyLexRSM.git"
    COMMIT=21bb4dc1ee5e9e4407d0530dd083f43e958b13ba
    SPARSE="/examples/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="LazyLexRSM CAV 2024 .prob programs (A71uuY/LazyLexRSM, pinned commit)"
    ;;
  acn-popl18)
    # Agrawal, Chatterjee and Novotny (POPL 2018): their artifact's examples/, imported as a set of its own although
    # LazyLexRSM's 133 copies of the three experiment directories are byte-identical (duplicates are dropped in a
    # paper's experiment list, not here).  MIT.  script/gen_lexrsm_qhes.py --source acn makes the .qhes questions.
    DEST="benchmarks/QFL/termination/acn-popl18-src"
    URL="https://github.com/Sheshansh/prob_termination.git"
    COMMIT=71044159dceb874cddb2bb23219c6ead2d4bfb5c
    SPARSE="/implementation/examples/ /LICENSE"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Agrawal-Chatterjee-Novotny POPL 2018 examples (Sheshansh/prob_termination, pinned commit)"
    ;;
  takisaka-toplas21)
    # Takisaka, Oyabu, Urabe and Hasuo, Ranking and Repulsing Supermartingales for Reachability in Randomized
    # Programs (TOPLAS 43(2), 2021, doi:10.1145/3450967): the 71 .pp models of the paper's Section 8 (Experiment 1:
    # 27 programs in two copies that differ only in the terminal region; Experiments 2 and 3: 8 and 9).  GPL-2.0.
    # script/gen_takisaka_qhes.py makes the bound questions.
    DEST="benchmarks/QFL/bounds/takisaka-toplas21-src"
    URL="https://github.com/takisaka/Impl_newSupermartingale.git"
    COMMIT=c1dd1c3c53c4431ea77530a775be45eb8a48ee38
    SPARSE="/models/PP/ /COPYING.txt"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Takisaka et al. TOPLAS 2021 .pp models (takisaka/Impl_newSupermartingale, pinned commit)"
    ;;
  heim-thesis)
    # The twelve thesis-heim-*.issy games of the artifact of P. Heim's Ph.D. thesis (Zenodo record 21706885, one
    # 5.4 MB zip; Unlicense by the artifact's default, benchmarks/ has no licence of its own).  They are the
    # artifact's only .issy sources that the benchmark repository behind the submodule
    # infinite-state-reactive-synthesis-benchmarks lacks; expected results are its scripts/benchmarks.py's, copied
    # into script/issy_expected.txt.  script/gen_issy_hes.py --src benchmarks/upstream/heim-thesis --out
    # benchmarks/muCLP/issy-thesis makes the .hes inputs.
    DEST="benchmarks/upstream/heim-thesis"
    URL="https://zenodo.org/api/records/21706885/files/artifact-heim-thesis.zip/content"
    SHA256=e55b2fd3b833e4757810f5f2e5cd5445d7081db0a6c67f5684af3ddedfbca705
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Heim thesis artifact's thesis-only issy games (12), Zenodo record 21706885"
    ;;
  # ---- issy-route corpora of the MuStrat evaluation (corpora-nthwit-1110): sweap, Temos, Syntheos ----
  sweap)
    # sweap (Azzopardi, Di Stefano and Piterman, github.com/shaunazzopardi/sweap): the 143 .prog games of
    # benchmarks/sweap/ and the translator that reads them (src/), GPL-3.0.  script/gen_sweap_hes.py translates
    # each with sweap's own `--translate issy` and makes the .hes inputs with script/gen_issy_hes.py.
    DEST="benchmarks/upstream/sweap"
    URL="https://github.com/shaunazzopardi/sweap.git"
    COMMIT=07c06edb87c456a20e772a2621cdfed8353f5151
    SPARSE="/src/ /benchmarks/sweap/ /benchmarks/scripts/process_logs.py /LICENSE /COPYING /requirements.txt"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="sweap's .prog games and translator (shaunazzopardi/sweap, pinned commit)"
    ;;
  temos-pldi22)
    # Temos (Choi, Finkbeiner, Piskac and Santolucito, PLDI 2022): the 16 TSL-MT specifications of its evaluation,
    # branch art-eval-pldi22, AGPL.  script/gen_temos_tslmt.py translates them and makes the .hes inputs.
    DEST="benchmarks/upstream/temos-pldi22"
    URL="https://github.com/Barnard-PL-Labs/temos.git"
    COMMIT=6eb22b2f9339917c3a6d7e3533f9c496455e26de
    SPARSE="/benchmarks/ /LICENSE.md"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Temos PLDI 2022 TSL-MT specifications (Barnard-PL-Labs/temos art-eval-pldi22, pinned commit)"
    ;;
  syntheos-cav25)
    # Syntheos (Rodriguez, Gorostiaga and Sanchez, CAV 2025): the 104 LTLt specifications of specs/ and the expected
    # results tests/golden/baseline.json; no licence.  script/gen_ltlt_issy.py translates them and makes the .hes inputs.
    DEST="benchmarks/upstream/syntheos"
    URL="https://github.com/imdea-software/syntheos.git"
    COMMIT=38268e41e17c67feb4ee2b2883f18e8f3cc2bfce
    SPARSE="/specs/ /tests/golden/baseline.json"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Syntheos CAV 2025 LTLt specifications (imdea-software/syntheos, pinned commit)"
    ;;
  heim-thesis-rodriguez)
    # The 41 cav2{3,5}-rodriguez-*.yaml of Heim's thesis artifact (the zip heim-thesis reads): copies of Syntheos's
    # lazySynth and dynamics specifications.  script/gen_ltlt_issy.py --thesis makes their .hes inputs.
    DEST="benchmarks/upstream/heim-thesis-rodriguez"
    URL="https://zenodo.org/api/records/21706885/files/artifact-heim-thesis.zip/content"
    SHA256=e55b2fd3b833e4757810f5f2e5cd5445d7081db0a6c67f5684af3ddedfbca705
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Heim thesis artifact's Rodriguez-Sanchez LTLt copies (41), Zenodo record 21706885"
    ;;
  heim-thesis-prog)
    # The 22 .prog games of Heim's thesis artifact (the zip heim-thesis reads): cav25-azzopardi-* (15) and
    # tacas16-neider-game-* (7), in an earlier version of sweap's format than the sweap commit fetched by `sweap` (no
    # completion attribute; 16 equal that commit's game of the same name once `[completion=stutter]` is added).  The artifact states no licence for benchmarks/; the games are sweap's
    # (GPL-3.0), so they are fetched, never redistributed.  script/gen_sweap_hes.py --progs makes their .hes inputs
    # with sweap's translator (fetch `sweap` first).
    DEST="benchmarks/upstream/heim-thesis-prog"
    URL="https://zenodo.org/api/records/21706885/files/artifact-heim-thesis.zip/content"
    SHA256=e55b2fd3b833e4757810f5f2e5cd5445d7081db0a6c67f5684af3ddedfbca705
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Heim thesis artifact's sweap-format .prog games (22), Zenodo record 21706885"
    ;;
  # ---- end of the issy-route corpora of corpora-nthwit-1110 ----
  popl2024)
    # Heim and Dimitrova, Solving Infinite-State Games via Acceleration (POPL 2024): the artifact's 47 muCLP
    # inputs, benchmarks/hes/ of artifact-content.zip.  Zenodo record 8424953 holds one 3.8 GB zip (md5
    # 2b9ba986b1d85edfac6b7e724ccd4b1d) of a virtual machine image and that 68 MB zip, which it stores
    # uncompressed at bytes 78-70949203; only that range is downloaded, and SHA256 is the inner zip's.  The
    # same zip's benchmarks/ holds each input's game as a .rpg file (MIT licence, benchmarks/LICENSE), and
    # rpgencode (rpglib at 2ddb0a8) writes all 47 inputs from those games byte for byte (`rpgencode muclp <
    # NAME.rpg`).
    DEST="benchmarks/muCLP/popl2024"
    URL="https://zenodo.org/api/records/8424953/files/artifact-popl2024-60.zip/content"
    RANGE=78-70949203
    SHA256=c299966828fb525b73c46cf45b560108ecca1f3297beb0620f5b0eaf920bf6fb
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="POPL 2024 (Heim, Dimitrova) artifact's muCLP inputs (47), Zenodo record 8424953, one byte range"
    ;;
  cav2018term)
    # The C termination benchmarks of the aeval repository, branch term, directory c_bench_term.
    # Upstream's term_02.c and term_03.c declare y twice and never declare z, so they do not
    # compile; the patch renames the second declaration.
    DEST="benchmarks/C/termination/cav2018term"
    SUB="benchmarks/upstream/aeval"
    KIND=copy_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="aeval (branch term) c_bench_term from the aeval submodule, copied and patched"
    ;;
  aeval-nonterm)
    # The C non-termination benchmarks of the aeval repository, branch term, directory c_bench_nonterm: 176 programs
    # beside the 171 terminating ones of cav2018term, each with a transition-system twin of the same name in
    # bench_nonterm/ (FreqTerm's own input format).  Every program is meant non-terminating; the file names are the
    # SV-COMP names of the programs they were derived from, so a name saying true-termination is not the label
    # (script/fetch/aeval-nonterm.notes.md, and the expected verdicts in script/fetch/aeval-nonterm.expected).
    # Upstream's Swingers_false-termination_true-no-overflow-version-1.c assigns an undeclared max where its twin and
    # the other Swingers programs assign samantha, so it does not compile; the patch renames it.
    DEST="benchmarks/C/termination/aeval-nonterm"
    SUB="benchmarks/upstream/aeval"
    KIND=copy_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="aeval (branch term) c_bench_nonterm from the aeval submodule, copied and patched"
    ;;
  svcomp-nonterm)
    # SV-COMP's known non-terminating programs: the input file of every verification task in a termination-* directory
    # of the sv-comp submodule (sv-benchmarks) whose termination property has expected_verdict false, 85 programs
    # (the 7 witness-validation tasks of termination-restricted-15/witnesses/ are tasks about Ex02.c, which is one of
    # the 85).  The labels are SV-COMP's, given under C's semantics (machine integers); the expected verdicts under
    # termCOMP's unbounded reading are in script/fetch/svcomp-nonterm.expected.  Upstream's bytes; a preprocessed .i
    # input is placed under its stem with .c, so that the T2 generator, which translates *.c, reads it.
    DEST="benchmarks/C/termination/svcomp-nonterm"
    SUB="benchmarks/upstream/sv-comp"
    SUBSPARSE=$SVCOMP_SPARSE
    KIND=copy_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH=""
    NOTE="SV-COMP termination tasks expected false, from the sv-comp submodule, copied"
    ;;
  rers2018-icse23)
    # The three RERS 2018 Sequential Reachability programs (Problem10, Problem13, Problem16) on which Han and He's
    # recurrent-set learner RSLearn (ICSE 2023, doi:10.1109/icse48619.2023.00115, Table III, 6 h limit) was run: event-
    # condition-action loops reading inputs forever, each non-terminating per the paper (RSLearn proves Problem10 and
    # Problem13; Ultimate Problem10).  SV-COMP's copies (c/eca-rers2018, the RERS programs with SV-COMP's error
    # functions; Apache-2.0 per its License.txt), copied from the sv-comp submodule.  The expected verdicts under
    # termCOMP's unbounded reading are in script/fetch/rers2018-icse23.expected.
    DEST="benchmarks/C/termination/rers2018-icse23"
    SUB="benchmarks/upstream/sv-comp"
    SUBSPARSE=$SVCOMP_SPARSE
    KIND=copy_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH=""
    NOTE="RERS 2018 programs of ICSE 2023 Table III, from the sv-comp submodule, copied"
    ;;
  fse2022)
    # The FSE 2022 termination-bug benchmarks (programs extracted from real termination bugs, each
    # with a terminating _T and a non-terminating _NT version), directory benchmark/ of the
    # submodule.  The .c files are upstream's bytes.  Upstream calls __VERIFIER_nondet_* functions
    # without declaring them; C accepts that as an implicit declaration, C++ does not, so the patch
    # declares the one nondet function each of the two .cpp files that call one uses.
    DEST="benchmarks/C/termination/fse2022"
    SUB="benchmarks/upstream/fse2022-termination"
    KIND=copy_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="FSE 2022 termination benchmarks from the fse2022-termination submodule, copied and patched"
    ;;
  adtrem-ijcar20)
    # De Angelis, Fioravanti, Pettorossi and Proietti, Removing Algebraic Data Types from
    # Constrained Horn Clauses Using Difference Predicates (IJCAR 2020): the authors' archive of 169 problems, each in four
    # forms -- CHC-source (the clauses, SMT-LIB), CHC-source-prolog, CHC-transformed (after ADT
    # removal, for the problems it succeeded on) and DTT-nolemmas (Reynolds and Kuncak's original
    # first-order encoding).  The page still serves it beside the journal version below.  The
    # files are placed as upstream wrote them.  Two inputs of this repository's own are made beside
    # them, in length-lemma/: copies of CHC-source/clam/goal2 and goal4 to which the patch adds a
    # recursive length function and the lemma that it is positive on a non-empty list (a set-info
    # claim the reader must prove before using).  Upstream's own files are not patched.
    DEST="benchmarks/CHC/ADTs/ADTRem-benchmarks"
    URL="https://fmlab.unich.it/adtrem/adtrem-ijcar20/ADTRem-benchmarks.tgz"
    SHA256=6fb3630b6c980a90ec9f5c6d75fe65f368c81a35dfd212a2f39fce54f2ba676c
    KIND=tgz_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="ADTRem IJCAR 2020 benchmarks (169 problems), the authors' archive, and two hinted copies"
    ;;
  verimap-predicate-pairing)
    # The relational verification problems of De Angelis, Fioravanti, Pettorossi and Proietti, as the authors' own
    # VeriMAP translation writes them: the CHCsBPP archive of the predicate-pairing page (Predicate Pairing for Program
    # Verification, TPLP 2018) holds, for each of the paper's 163 problems, the clauses VeriMAP generated from a pair of
    # programs and a relational property, before the transformation, in Prolog and in Z3's fixedpoint format
    # (declare-rel, rule, query), which CoAR's SMT-LIB reader takes.  All 163 are placed in tplp2018/ under upstream's
    # names with the extension .smt2; two of them, INJ/product and MON/barthe2 of the authors' SAS 2016 suite, are also
    # placed at the top under those names.  A further file is this repository's own: a copy of MON/barthe2 that the
    # patch changes to enter both copies of the loop at an arbitrary start (i, x) they share, with i >= 0, instead of
    # upstream's i = x = 0.  The page states no licence, so the files are fetched rather than shipped.  The GitHub
    # Pages repository is pinned at a commit and the archive by its checksum.
    DEST="benchmarks/CHC/relational/VeriMAPRel"
    URL="https://raw.githubusercontent.com/chc-lab/chc-lab.github.io/b2b37c1a8b3605f1135c3d9deb7ab47ff7fda107/archive/predicate-pairing/CHCsBPP.tar.bz2"
    SHA256=6b35406b95486b3509e79a948c7d3152377c5348a325176b3e613fdfa5b00d1a
    KIND=tgz_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    # The placed files are the only *.smt2 there and in tplp2018/.
    BESIDE='*.smt2'
    NOTE="VeriMAP's CHCs of the 163 relational problems of the TPLP 2018 CHCsBPP archive (tplp2018/), two of them also under their SAS 2016 names (INJ/product, MON/barthe2), and a patched copy of MON/barthe2 with a generalised start"
    ;;
  cav2015ltl)
    # The LTL benchmarks of Dietsch, Heizmann, Langenfeld and Podelski, Fairness Modulo Theory, CAV
    # 2015: the coolant examples, Cook and Koskinen's decision-predicates programs and the RERS 2012
    # problems, from the Ultimate repository's examples.  That repository is about 1 GB, so it is
    # neither a submodule nor cloned: a blob-less, depth-1 clone of the pinned commit checks out only
    # the three directories.  Upstream's 13-windows_os_frag1.c initialises A and R, which it never
    # declares, where it means its globals a and r; the patch writes a and r.
    DEST="benchmarks/C/ltl/cav2015ltl"
    URL="https://github.com/ultimate-pa/ultimate.git"
    COMMIT=4636c3456d240cfb917098e460415d4effcbe3ae
    SPARSE="/trunk/examples/LTL/coolant/ /trunk/examples/LTL/koskinen/ltlcmodelchecker-benchmarks/ /trunk/examples/LTL/rers2012/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="CAV 2015 LTL benchmarks from ultimate-pa/ultimate trunk/examples/LTL, sparse checkout, patched"
    ;;
  ltlverp)
    # The LTL benchmarks of Chatterjee, Goharshady, Goharshady, Karrabi and Zikelic, Sound and Complete Witnesses
    # for Template-Based Verification of LTL Properties on Polynomial Programs, FM 2024: 318 integer programs (297
    # TermComp'22 C-Integer, 21 SV-COMP'22 nla-digbench), each the product with a Buechi automaton of four LTL
    # properties (RA, OV, RC, PR: the automaton of the property, read universally, -p ltsbuchi) and of their
    # negations (RA-not, ...: read existentially, -p ltsexbuchi), in T2's format extended by BUCHI and PRE lines.
    # The repository (GPL-3.0) is 136 MB with its artifact zip and solver binaries, so it is neither a submodule
    # nor cloned: a blob-less, depth-1 fetch of the pinned commit checks out benchmarks/ only.
    DEST="benchmarks/LTS/ltl/ltlverp"
    URL="https://github.com/ekgma/LTL-VerP.git"
    COMMIT=bb34e73f54662e29d430773510f12956a6930a12
    SPARSE="/benchmarks/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="LTL-VerP (FM 2024) product transition systems, sparse checkout of the pinned commit"
    ;;
  jacm2017)
    # The T2 transition systems of the CTL* benchmarks of Cook, Khlaaf and Piterman, Verifying Increasingly Expressive
    # Temporal Logics for Infinite-State Systems, J. ACM 64(2), 2017 (its Fig. 6, which repeats Fig. 4 of their CAV 2015
    # paper and adds the linear-past program "Cancel I/O"), from the T2 fork github.com/hkhlaaf/T2 (directory test/).
    # The files of the CAV 2015 rows are taken at the last commit whose src/programTests.fs still registers them in the
    # paper's order (it later dropped the PostgreSQL programs and Bench 3 and changed three files), the linear-past
    # program at master; master's versions of the three changed files are placed under master/.  T2 states each
    # property in the test registration, not in the file, so the files carry none: NOTES.md lists them.
    DEST="benchmarks/LTS/ctl/jacm2017"
    URL="https://github.com/hkhlaaf/T2.git"
    COMMIT="0fa2003cb36664e24eddbcd73491bee0f20d7d0d fcfcac2c5c65cb474264e8de2feea9696e861454"
    KIND=git_blobs
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="J. ACM 2017 CTL* benchmarks (Cook, Khlaaf, Piterman) from hkhlaaf/T2 test/, two pinned commits, blobs only"
    ;;
  t2-cav13ctl)
    # The 28 T2 transition systems of T2's CTL regression set test/cav13-ctl-examples, from github.com/mmjb/T2 at
    # master.  By their variables and properties P1-P28 are the programs of rows 1-28 of Figure 7 of Cook and Koskinen,
    # Reasoning about Nondeterminism in Programs, PLDI 2013, and their comments are E-HSF's clause notation (Beyene,
    # Popeea, Rybalchenko, CAV 2013); neither is stated by T2.  T2 states each property in a test registration
    # (src/programTests.fs), not in the file, so the files carry none: NOTES.md lists them, and the tracked
    # benchmarks/LTS/mucal/t2_cav13ctl/*.mucal state them for -p ltsmucal.
    DEST="benchmarks/LTS/ctl/cav13ctl"
    URL="https://github.com/mmjb/T2.git"
    COMMIT="10f137385078750799e28bbb441d2cdca00cb40e"
    KIND=git_blobs
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="T2's CTL regression set cav13-ctl-examples (28 programs) from mmjb/T2 test/, pinned commit, blobs only"
    ;;
  anant-dynamite)
    # The 29 non-linear non-terminating C programs of Cook, Fuhs, Nimkar and O'Hearn's Anant (the p*.c set), in the
    # C form of Le, Antonopoulos, Fathololumi, Koskinen and Nguyen's DynamiTe (OOPSLA 2020); Han and He's recurrent-set
    # learner RSLearn (ICSE 2023) reports per-program results on them (its Table II).  The repository carries no
    # licence, so the files are fetched rather than shipped: a blob-less, depth-1 fetch of the pinned commit checks
    # out benchmarks/nontermination-anant/ only.  Every program is non-terminating.
    DEST="benchmarks/C/termination/anant-dynamite"
    URL="https://github.com/letonchanh/dynamite.git"
    COMMIT=ce5b3edd23d1cd7eb3893b76db94f931d767cfc6
    SPARSE="/benchmarks/nontermination-anant/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Anant's 29 non-linear non-terminating C programs in DynamiTe's C form, sparse checkout of the pinned commit"
    ;;
  freqhorn)
    # The CHC benchmarks FreqHorn ships (Fedyukovich, Prabhu, Madhukar and Gupta, Quantified Invariants via
    # Syntax-Guided Synthesis, CAV 2019, whose 137 array programs are among them, and the FMCAD 2018 and FSE 2022
    # papers' sets): bench_horn and bench_horn_multiple (528 satisfiable systems, 191 of them over arrays) and
    # bench_horn_cex (79 unsatisfiable ones).  The repository's only licence file is SeaHorn's (Carnegie Mellon
    # University, BSD-style), so the files are fetched rather than shipped: a blob-less, depth-1 fetch of the pinned
    # commit checks out the three directories only.
    DEST="benchmarks/CHC/freqhorn"
    URL="https://github.com/freqhorn/freqhorn.git"
    COMMIT=8268f34dc150144ccf165186a9d281820998c8ab
    SPARSE="/bench_horn/ /bench_horn_multiple/ /bench_horn_cex/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="FreqHorn's CHC benchmarks (607), sparse checkout of the pinned commit"
    ;;
  hornspec-pldi2021)
    # The 65 CHC benchmarks of HornSpec (Prabhu, Fedyukovich, Madhukar and D'Souza, Specification Synthesis with
    # Constrained Horn Clauses, PLDI 2021: 43 derived from CHC-COMP, 22 from common verification patterns; non-linear,
    # integer, LIA), which Gu, Tsukada and Unno's optimal CHC solving (POPL 2023) also ran.  Upstream's bench31.smt2
    # has the ill-formed atom (>= x0) in one clause body, which no SMT-LIB reader accepts; the patch reads it as
    # (>= x0 1), the bound the next clause puts on the same variable.  The repository's only licence file is
    # SeaHorn's, so the files are fetched rather than shipped: a blob-less, depth-1 fetch of the pinned commit (the
    # last to change bench_pldi21/) checks out that directory only.  Software Heritage holds the commit.
    DEST="benchmarks/CHC/hornspec-pldi2021"
    URL="https://github.com/freqhorn/hornspec.git"
    COMMIT=0cd94f7aa7508740d0bb1d43efaa2e55db7fca7d
    SPARSE="/bench_pldi21/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="HornSpec PLDI 2021 CHC benchmarks (65), sparse checkout of freqhorn/hornspec, one atom patched"
    ;;
  fjmc-esop2013)
    # The Featherweight Java programs of Kobayashi and Igarashi, Model-Checking Higher-Order Programs with Recursive
    # Types, ESOP 2013, as the paper's page serves them one file each ("Programs used in the experiments"): the nine
    # rows this repository tracked until 2026-11-09 (the page's tenth, list_even.java, never was).  No licence is
    # stated, so they are fetched.  Neither the Internet Archive nor Software Heritage held the files on 2026-11-09
    # (the Archive has the index page only), so the manifest's sha256 is the only record of their content.
    DEST="benchmarks/Java/safety/esop2013"
    URL="https://www-kb.is.s.u-tokyo.ac.jp/~koba/fjmc/exp/"
    KIND=url_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="ESOP 2013 FJ programs (Kobayashi, Igarashi), nine files of the paper's page"
    ;;
  muhorsar-lics2015)
    # The Java programs of Kobayashi and Li, Automata-Based Abstraction Refinement for muHORS Model Checking, LICS
    # 2015 (its Table II), from muhorsar.bench/B/source/ of the archive the paper links: the thirteen this repository
    # tracked until 2026-11-09 (the archive's nat-e.java and nat2.java never were).  No licence is stated, so they
    # are fetched.  Neither the Internet Archive nor Software Heritage held the archive on 2026-11-09.
    DEST="benchmarks/Java/safety/lics2015"
    URL="https://www-kb.is.s.u-tokyo.ac.jp/~li-xin/muhorsar/muhorsar.zip"
    SHA256=887b6e026e06887b65f92ad29632863bad3447bc3809776a06ebfdae99ccd24f
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="LICS 2015 Java programs (Kobayashi, Li), muhorsar.zip of the paper's page"
    ;;
  mufolder-tacas20)
    # The benchmark formulas of MuFolder, the fold/unfold transformer of Kobayashi, Fedyukovich and Gupta, Fold/Unfold
    # Transformations for Fixpoint Logic, TACAS 2020 (its Table 1), as the tool's page serves them ("The example programs
    # are available here").  First-order fixpoint (MuArith) validity problems in SMT-LIB2 syntax with mu/nu marker
    # constants, read by -p muclp (lib/muCLP/fixSmt2.ml).  No licence is stated, so they are fetched.
    DEST="benchmarks/muCLP/mufolder-tacas20"
    URL="https://www.kb.is.s.u-tokyo.ac.jp/~koba/mu/bench_fold.zip"
    SHA256=c1a0b8f6a0f3c249db264fa1c272dc8ce8c74ec4eac31a02d92315292d5e9abf
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="MuFolder TACAS 2020 formulas (Kobayashi, Fedyukovich, Gupta), bench_fold.zip of the tool's page"
    ;;
  rethfl-ack)
    # One extended CHC (disjunctive heads) that ReTHFL -- Katsura, Iwayama, Kobayashi and Tsukada, A New
    # Refinement Type System for Automated nu-HFL(Z) Validity Checking, APLAS 2020 -- generated for its PCSat
    # backend from an Ackermann program, committed upstream as scripts/ack/ack.in.  The repository carries no
    # licence, so the file is fetched rather than shipped.
    DEST="benchmarks/pCSP/rethfl"
    URL="https://github.com/hopv/rethfl.git"
    COMMIT=5ed9d34ebd7c493f4ceb0c56dbf3bd26624806e0
    SPARSE="/scripts/ack/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="ReTHFL's scripts/ack/ack.in (APLAS 2020 tool), sparse checkout of the pinned commit"
    ;;
  rethfl-inputs|hflmc2-inputs|muhfl-inputs|mufu-inputs)
    # The HES inputs (.in, .hfl) of three HFL(Z) validity checkers (and of MuFU, below), for -p hfl: ReTHFL (Katsura, Iwayama,
    # Kobayashi and Tsukada, APLAS 2020), hflmc2 = PaHFL (Iwayama, Kobayashi, Suzuki and Tsukada, SAS 2020)
    # and MuHFL (Kobayashi, Tanahashi, Sato and Tsukada, POPL 2023; the repository kamocyc/muapprox).  None of
    # the three repositories carries a licence, so the files are fetched, never shipped.  MuHFL's
    # benchmark/inputs reaches benchmark/prog and benchmark/prog2 through symbolic links, which a sparse
    # checkout would leave dangling, so those two are listed as directories of their own.
    case $1 in
    rethfl-inputs) URL="https://github.com/hopv/rethfl.git"; COMMIT=cca07d6cef8224f585157252f6b958f5ba3a8341
                   SPARSE="/input/"; NOTE="ReTHFL's input/ (HES), sparse checkout of the pinned commit" ;;
    hflmc2-inputs) URL="https://github.com/Hogeyama/hflmc2.git"; COMMIT=79e20958159ecb2cdd06188c2a4ae3c3694f9465
                   SPARSE="/input/"; NOTE="hflmc2's (PaHFL's) input/ (HES), sparse checkout of the pinned commit" ;;
    muhfl-inputs)  URL="https://github.com/kamocyc/muapprox.git"; COMMIT=5fd3a1b6d98e504c6be019e4061dce917610a975
                   SPARSE="/benchmark/inputs/ /benchmark/paper/ /benchmark/prog/ /benchmark/prog2/"
                   NOTE="MuHFL's benchmark inputs (HES), sparse checkout of the pinned commit" ;;
    # MuFU, the asynchronous unfold/fold transformer of Al Ameen, Kobayashi and Sato (FLOPS 2022, SCP 2024): the .in
    # files (first-order %HES) under input/; MIT licence, fetched like the other three for uniformity.
    mufu-inputs)   URL="https://github.com/phaysaal/MuFU-Transformer.git"; COMMIT=e0922629d67efc3fff2c93a28dd32aae8039afdc
                   SPARSE="/input/"; NOTE="MuFU's input/ (.in, first-order HES), sparse checkout of the pinned commit" ;;
    esac
    DEST="benchmarks/HFL/fetched/${1%-inputs}"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    ;;
  rethfl-aplas2020)
    # The extended CHC systems ReTHFL (the same tool) writes for PCSat on the ten nu-HFL(Z) non-termination
    # benchmarks of its repository (benchmark/inputs/higher_nonterminating/, the inputs of its APLAS 2020
    # experiments), with its default options and with --no-inlining, and for their ten OCaml versions
    # (ml/*.ml) after ml2hfl -non-termination (with a patch the build applies, so that unfoldr_nonterm.ml translates): 40 systems,
    # generated rather than fetched, by
    # script/gen_rethfl_pcsp.sh with a ReTHFL and an ml2hfl that script must build first (--build DIR, then
    # RETHFL=... ML2HFL=...).  Not in `materialised` because it needs that build.  The systems are deterministic for the
    # pinned ReTHFL commit, so the manifest pins each one; they are not the files ReTHFL wrote in 2020, whose names
    # were random and whose numbering of unknowns and variables came from an older commit.
    DEST="benchmarks/pCSP/rethfl-aplas2020"
    KIND=generate
    GEN=script/gen_rethfl_pcsp.sh
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="ReTHFL's extended CHC for its higher_nonterminating inputs, generated by script/gen_rethfl_pcsp.sh"
    ;;
  linarb-regen)
    # SeaHorn's small-step CHC encoding of the C programs of the LinearArbitrary-SeaHorn submodule, regenerated
    # in place of the 2021 set of benchmarks/CHC/LinearArbitrary (generator unrecorded; cut down to the cited files in
    # benchmarks/CHC/LinearArbitrary_kept on 2026-11-03 and removed on 2026-11-08; the generator reads the full set
    # from the history).
    # script/gen_linear_arbitrary_chc.sh runs SeaHorn's published Docker image, pinned by digest, on every upstream
    # path that script/fetch/linarb-regen.mapping gives for a tracked name, patches the uninitialised-local
    # nondeterminism idiom into an external declaration first, reads the play/neha-examples programs written in the
    # Compass suite's conventions through script/fetch/linarb-regen-compass.pl, and places only the outputs that pass
    # its checks (SeaHorn found the assertion, or proved it in its front end for a program listed as discharged; z3 does
    # not decide them against the name's verdict or the tracked file's); DEST/MANIFEST.tsv records the image, the command, the
    # submodule commit and every file's hashes and outcome, and every SeaHorn output is compared with the sha256
    # pinned in script/fetch/linarb-regen.pinned (a difference fails the fetch and is listed).  Not a .manifest:
    # which outputs are placed depends on z3's budget, so --verify has nothing fixed to check.  Needs Docker and z3,
    # so it is not in `materialised`.
    DEST="benchmarks/CHC/LinearArbitrary_regen2026"
    SUB="benchmarks/upstream/LinearArbitrary-SeaHorn"
    KIND=generate
    GEN=script/gen_linear_arbitrary_chc.sh
    NOTE="LinearArbitrary C programs as SeaHorn small-step CHC, generated in SeaHorn's Docker image"
    ;;
  termcomp-t2)
    # termCOMP's C category (the C/ programs of the TPDB submodule benchmarks/upstream/term-comp) as T2 transition systems,
    # translated by CoAR's own Athena route (Ptr2ArrFC on Frama-C, clang 19, llvm2lts) under termCOMP's C reading
    # (integers without a range, unbounded regions, hoisting), in a Docker image script/gen_termcomp_t2.sh builds from
    # this checkout.  It replaces the T2 files the repository tracked under benchmarks/LTS/term-comp, written by an
    # earlier version of the same pipeline; the few programs the route translates only under a field that assumes
    # something of the program are generated by termcomp-t2-assumed.  DEST/MANIFEST.tsv records the CoAR commit, the image and every tool's version,
    # the configuration and every program's outcome and hashes, and every output is compared with the sha256 pinned
    # in script/fetch/termcomp-t2.pinned (a difference fails the fetch and is listed).  Not a .manifest: the outputs
    # are a function of the image, which is built, not pinned.  Needs Docker and an 8 GB image, so it is not in
    # `materialised`.
    DEST="benchmarks/LTS/termination/term-comp_llvm2lts"
    SUB="benchmarks/upstream/term-comp"
    KIND=generate
    GEN=script/gen_termcomp_t2.sh
    NOTE="termCOMP's C programs as T2, generated by CoAR's Athena route in a Docker image built from this checkout"
    ;;
  fp-svcomp-smt|fp-svcomp-chc)
    # Floating-point verification conditions of SV-COMP tasks (sv-benchmarks 06ef45a2a18) used as solver regression
    # inputs: eleven QF_FP scripts (fp-svcomp-smt, benchmarks/SMT/fp-svcomp) and five Horn-clause files
    # (fp-svcomp-chc, benchmarks/CHC/fp-svcomp), written by script/gen_fp_svcomp.py from the tasks' statements
    # transcribed in it (no file is read; standard Python only) and compared with script/fetch/fp-svcomp.pinned.
    # They replace benchmarks/SMT/simple/fp_*.smt2 and benchmarks/CHC/simple/fp_sqrt_taylor_poly_below_*_sat.smt2;
    # script/check_smoke.sh writes them when missing.  Two entries, since each part lives under its own format.
    if [ "$1" = fp-svcomp-smt ]; then DEST="benchmarks/SMT/fp-svcomp"; GENARGS="--part smt"
    else DEST="benchmarks/CHC/fp-svcomp"; GENARGS="--part chc"; fi
    KIND=generate
    GEN=script/gen_fp_svcomp.py
    NOTE="SV-COMP floating-point verification conditions (${GENARGS#--part } part), generated by script/gen_fp_svcomp.py"
    ;;
  sat-petite)
    # 90 CNF formulas of the ordering principle (op), its total variant (op -t) and the graph ordering principle on
    # complete graphs (gop --complete), n = 2..19, written by cnfgen 0.7.1 on networkx 2.2 under Python 2.7 (pinned
    # PyPI source archives, never installed); 54 of them (-alt) are that output with every '-2' replaced by '2'.
    # script/gen_sat_petite.sh writes them; the manifest gives each file's cnfgen arguments and the sha256 of the
    # file the tree tracked until 2026-11-09, which every regenerated file matched.  Needs python2, so it is not in
    # `materialised`.  The expected verdicts (the 54 -alt files sat, each certified by a model checked against every
    # clause; the 36 others unsat, the ordering principle) are script/fetch/sat-petite.expected, which
    # script/check_sat_agreement.sh reads.
    DEST="benchmarks/SAT/petite"
    KIND=generate
    GEN=script/gen_sat_petite.sh
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="cnfgen 0.7.1 ordering-principle CNFs, generated by script/gen_sat_petite.sh (needs python2)"
    ;;
  hors-aaai2025)
    # The 21 HOSAT problems of benchmarks/HOSAT/AAAI2025 (the maintainer's AAAI 2025 instances, tracked) as the
    # recursion schemes with alternating automata HOMCSat's reduction gives them, written by main.exe's printer
    # (script/gen_hors_aaai2025.sh), compared with script/fetch/hors-aaai2025.pinned.  It replaces the 21 .hrs files
    # the repository tracked under the same path, made by an earlier reduction.  Needs main.exe built.
    DEST="benchmarks/HORS/AAAI2025"
    KIND=generate
    GEN=script/gen_hors_aaai2025.sh
    NOTE="HOSAT/AAAI2025 as recursion schemes, generated by main.exe's printer (HOMCSat's reduction)"
    ;;
  popl2014-games-uchc-printed)
    # The UCHC form of each one-kind game of benchmarks/muCLP/popl2014_games (Beyene, Chaudhuri, Popeea and
    # Rybalchenko, POPL 2014, Table 1; written here as muCLP, tracked), as main.exe's Printer prints it under
    # muclp_format UCHC (script/gen_popl14_uchc_printed.sh: three comment lines naming the paper and the source, the
    # expected verdict, then the printer's output), so that the muCLP file is the single source of this form; the
    # Buchi and parity games mix least and greatest fixpoints and the printer refuses them.  The manifest pins the 6
    # outputs; they are the files the repository tracked until 2026-11-25, which a printer of that day reproduced byte
    # for byte.  They are the only UCHC form of these games:
    # the hand-written encoding the repository also tracked was removed once the printed form answered every game it did.
    # Needs main.exe built.
    DEST="benchmarks/UCHC/popl2014_games_from_muclp"
    KIND=generate
    GEN=script/gen_popl14_uchc_printed.sh
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="POPL 2014 games as UCHC, printed by main.exe's Printer (muclp_format UCHC) from benchmarks/muCLP/popl2014_games"
    ;;
  chc-relational-cav2017)
    # The CHC form of each relational verification program of benchmarks/OCaml/relational/cav2017 (Unno, Torii and
    # Sakamoto, Automating Induction for Solving Horn Clauses, CAV 2017; tracked as OCaml), as CoAR's RCaml frontend
    # reduces it (script/gen_chc_relational_cav2017.sh: four comment lines naming the paper, the source and the
    # command, then what main.exe's SMT-LIB2 printer writes for the clauses RCaml's relational route solves), so that
    # the OCaml program is the single source of this form.  The manifest pins the outputs and, by their absence, the
    # programs the frontend does not reduce to clauses.  Needs main.exe built.
    DEST="benchmarks/CHC/relational/cav2017"
    KIND=generate
    GEN=script/gen_chc_relational_cav2017.sh
    MANIFEST="$MANIFESTS/$1.manifest"
    # The generated <stem>.smt2 sit beside the tracked hand conversions <stem>.ml.smt2 kept while the two forms
    # solve differently; the BESIDE glob names the generated files only.
    BESIDE='*.smt2'
    NOTE="CAV 2017 relational programs as CHC, printed by main.exe's printer (-p ml) from benchmarks/OCaml/relational/cav2017"
    ;;
  qfl-exponential-walks)
    # The QFL twins (-p qfl) of the pGCL programs of benchmarks/pGCL/bounds/exponential_walks (in-house, tracked), as
    # CoAR's pGCL frontend reduces them: each program's leading comment, then what main.exe -c ./config/solver/printer.json
    # -p pgcl prints (script/gen_qhes_from_pgcl.sh), compared with script/fetch/qfl-exponential-walks.pinned.  It
    # replaces the 90 .qhes files the repository tracked under the same path, written by hand beside the programs.
    # Needs main.exe built.
    DEST="benchmarks/QFL/bounds/exponential_walks"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-exponential-walks.pinned benchmarks/pGCL/bounds/exponential_walks"
    NOTE="pGCL/bounds/exponential_walks as QFL problems, generated by main.exe's printer (-p pgcl)"
    ;;
  qfl-assertion-violation-walks)
    # The QFL problems (-p qfl) of the integer pGCL programs of benchmarks/pGCL/bounds/assertion_violation_walks (the
    # four listed programs of Abate, Edwards, Giacobbe, Punchihewa and Roy, LMCS 2026, written as pGCL here, tracked),
    # as CoAR's pGCL frontend reduces them (script/gen_qhes_from_pgcl.sh), compared with
    # script/fetch/qfl-assertion-violation-walks.pinned.  It replaces the 28 .qhes files the repository tracked under
    # the same path, written by hand over real arguments.  Needs main.exe built.
    DEST="benchmarks/QFL/bounds/assertion_violation_walks"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-assertion-violation-walks.pinned benchmarks/pGCL/bounds/assertion_violation_walks"
    NOTE="pGCL/bounds/assertion_violation_walks as QFL problems, generated by main.exe's printer (-p pgcl)"
    ;;
  qfl-omega-regular-walks)
    # The QFL twins (-p qfl) of the pGCL programs of benchmarks/pGCL/bounds/omega_regular_walks (re-encoded from the
    # equations of Abate, Giacobbe and Roy, CAV 2025; tracked), as CoAR's pGCL frontend reduces them: each program's
    # leading comment, then what main.exe -c ./config/solver/printer.json -p pgcl prints (script/gen_qhes_from_pgcl.sh),
    # compared with script/fetch/qfl-omega-regular-walks.pinned.  It replaces the 60 .qhes files over real arguments
    # the repository tracked under the same path.  Needs main.exe built.
    DEST="benchmarks/QFL/bounds/omega_regular_walks"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-omega-regular-walks.pinned benchmarks/pGCL/bounds/omega_regular_walks"
    NOTE="pGCL/bounds/omega_regular_walks as QFL problems, generated by main.exe's printer (-p pgcl)"
    ;;
  qfl-pareto-caching)
    # The QFL problems (-p qfl) of the pGCL programs of benchmarks/pGCL/bounds/pareto_caching (written in-house from the
    # hand-written .qhes of benchmarks/QFL/bounds/pareto_caching, a set of Kazuki Watanabe's, tracked), as CoAR's pGCL
    # frontend reduces them: each program's leading comment, then what main.exe -c ./config/solver/printer.json -p pgcl
    # prints (script/gen_qhes_from_pgcl.sh), compared with script/fetch/qfl-pareto-caching.pinned.
    # script/fetch/qfl-pareto-caching.queries lists the programs (all of them, no query appended: each states its own),
    # whose generated problems replace the hand-written .qhes of the same path.  The hand files no program reproduces
    # (several loops, a flag-based exit, nullary functions) stay beside DEST, so DEST is a subdirectory: a stem is the
    # program's path with `/` read as `_`.  Needs main.exe built.
    DEST="benchmarks/QFL/bounds/pareto_caching/from_pgcl"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-pareto-caching.pinned --queries script/fetch/qfl-pareto-caching.queries benchmarks/pGCL/bounds/pareto_caching"
    NOTE="pGCL/bounds/pareto_caching as QFL problems, generated by main.exe's printer (-p pgcl)"
    ;;
  qfl-diabolo)
    # The QFL problems (-p qfl) of the Diabolo programs of the submodule benchmarks/SGCL/bounds/diabolo (Zaiser, Murawski
    # and Ong, POPL 2025), as CoAR's SGCL frontend reduces them: each program with the bound of
    # script/fetch/qfl-diabolo.queries appended (the programs state none), printed by main.exe -c
    # ./config/solver/printer.json -p sgcl (script/gen_qhes_from_pgcl.sh), compared with script/fetch/qfl-diabolo.pinned.
    # It replaces the 46 .qhes files the repository tracked under the same path, written by hand from the same
    # programs.  Needs main.exe built.
    DEST="benchmarks/QFL/bounds/diabolo"
    SUB="benchmarks/SGCL/bounds/diabolo"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-diabolo.pinned --queries script/fetch/qfl-diabolo.queries benchmarks/SGCL/bounds/diabolo/benchmarks"
    NOTE="Diabolo's SGCL programs with a bound each, as QFL problems, generated by main.exe's printer (-p sgcl)"
    ;;
  qfl-non-polynomial-certificates)
    # The QFL problems (-p qfl) of the listed pGCL programs of benchmarks/pGCL/bounds/non_polynomial_certificates (the
    # examples of Chatterjee et al. CAV 2022, Feng et al. OOPSLA 2023 and Hark et al. POPL 2020 written as pGCL from the
    # papers, tracked), as CoAR's pGCL frontend reduces them: each program's leading comment, then what main.exe -c
    # ./config/solver/printer.json -p pgcl prints (script/gen_qhes_from_pgcl.sh), compared with
    # script/fetch/qfl-non-polynomial-certificates.pinned.  script/fetch/qfl-non-polynomial-certificates.queries lists
    # the programs, with no query appended (each states its own): those whose generated problem asks what a hand-written
    # .qhes of benchmarks/QFL/bounds/non_polynomial_certificates asked, which it replaces.  The hand files that stay
    # beside DEST are the ones no listed program reproduces.  Needs main.exe built.
    DEST="benchmarks/QFL/bounds/non_polynomial_certificates/from_pgcl"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-non-polynomial-certificates.pinned --queries script/fetch/qfl-non-polynomial-certificates.queries benchmarks/pGCL/bounds/non_polynomial_certificates"
    NOTE="pGCL/bounds/non_polynomial_certificates (listed programs) as QFL problems, generated by main.exe's printer (-p pgcl)"
    ;;
  qfl-uniform-sampling)
    # The QFL problems (-p qfl) of the listed pGCL programs of benchmarks/pGCL/bounds/uniform_sampling (figures of
    # Chatterjee et al. CAV 2022 and Example 25 of Feng et al. OOPSLA 2023, written as pGCL from the papers, tracked),
    # as CoAR's pGCL frontend reduces them (script/gen_qhes_from_pgcl.sh), compared with
    # script/fetch/qfl-uniform-sampling.pinned.  script/fetch/qfl-uniform-sampling.queries lists the programs, with no
    # query appended: those whose generated problem asks what a hand-written .qhes of
    # benchmarks/QFL/bounds/uniform_sampling asked, which it replaces.  Needs main.exe built.
    DEST="benchmarks/QFL/bounds/uniform_sampling/from_pgcl"
    KIND=generate
    GEN=script/gen_qhes_from_pgcl.sh
    GENARGS="--pin script/fetch/qfl-uniform-sampling.pinned --queries script/fetch/qfl-uniform-sampling.queries benchmarks/pGCL/bounds/uniform_sampling"
    NOTE="pGCL/bounds/uniform_sampling (listed programs) as QFL problems, generated by main.exe's printer (-p pgcl)"
    ;;
  muclp-requested)
    # The muCLP encodings of the C LTL programs of benchmarks/C/ltl/requested, written by CoAR's C LTL frontend
    # (main.exe -c ./config/solver/printer.json -p cltl) and compared with a pinned list of their checksums, so a
    # frontend change that alters an encoding is seen.  Needs main.exe built.  Not in `all`: the input directory,
    # the generator and its pin are not part of a public release, so there the entry has nothing to read.
    DEST="benchmarks/muCLP/requested"
    KIND=generate
    GEN=script/gen_muclp_requested.sh
    NOTE="muCLP encodings of C/ltl/requested's programs, generated by main.exe's printer (-p cltl)"
    ;;
  muclp-cav2015ltl)
    # The muCLP encodings of the 300 RERS 2012 programs of the CAV 2015 LTL benchmarks (benchmarks/C/ltl/cav2015ltl/
    # res2012, fetched by the cav2015ltl entry, which the generator runs when the corpus is absent), written by CoAR's
    # C LTL frontend (main.exe -c ./config/solver/printer.json -p cltl) by script/gen_muclp_cav2015ltl.sh and compared
    # with script/fetch/muclp-cav2015ltl.pinned, which also lists the sources the frontend refuses.  The corpus's other
    # 41 programs are encoded in the tracked benchmarks/muCLP/popl2023mod/cav2015ltl-hes.  Needs main.exe built.
    DEST="benchmarks/muCLP/cav2015ltl"
    KIND=generate
    GEN=script/gen_muclp_cav2015ltl.sh
    NOTE="muCLP encodings of the CAV 2015 LTL benchmarks' RERS 2012 programs, generated by main.exe's printer (-p cltl)"
    ;;
  muclp-mcrl2-examples | muclp-pbes-quotienting)
    # muCLP translations of two published sets of parameterised Boolean equation systems, made at fetch time from
    # the pinned sources by script/gen_muclp_pbes.sh (translator: script/pbes2muclp.py), each output compared with
    # script/fetch/<name>.pinned.  muclp-mcrl2-examples: mCRL2's examples/pbes/ at a pinned commit (Boost Software
    # License 1.0), seven PBESs, no other tool needed.  muclp-pbes-quotienting: the benchmarks of Neele, Willemse and
    # Groote's PBES quotienting papers (FACS 2018, SCP 2020), Zenodo record 3528142 (CC BY 4.0), 35 PBESs: six are
    # PBESs in the archive and are translated directly; 29 are generated from an mCRL2 specification and a
    # mu-calculus formula by mCRL2's own tools, which must be installed (MCRL2_BIN or PATH), with the commands of the
    # archive's run scripts (or, for a formula no run script uses, the commands its directory's script uses for the
    # others); mCRL2 rejects two of the 29 (a formula naming an undeclared action, a formula file cut short), which
    # the pin lists as refused, so 33 are placed.  Without mCRL2 the 29 are listed as not generated and the entry
    # fails after placing the six.  So muclp-pbes-quotienting is not in `all`; muclp-mcrl2-examples is.
    DEST="benchmarks/muCLP/${1#muclp-}"
    KIND=generate
    GEN=script/gen_muclp_pbes.sh
    GENARGS="${1#muclp-}"
    NOTE="muCLP translations of $([ "$1" = muclp-mcrl2-examples ] && echo "mCRL2's examples/pbes" || echo "the PBES quotienting benchmarks, Zenodo 3528142"), generated by script/pbes2muclp.py"
    ;;
  muclp-timesolver)
    # muCLP translations of TimeSolver's 289 examples (github.com/jkeiren/TimeSolver, MIT licence, at a pinned commit):
    # timed automata with timed modal mu-calculus properties as predicate equation systems over real-valued clocks
    # (Zhang and Cleaveland, RTSS 2005; Fontana and Cleaveland, FORMATS 2014).  script/gen_muclp_timesolver.sh fetches
    # the commit with git, translates each input with script/timesolver2muclp.py and compares every output with
    # script/fetch/muclp-timesolver.pinned.  Needs git and python3 only.
    DEST="benchmarks/muCLP/timesolver"
    KIND=generate
    GEN=script/gen_muclp_timesolver.sh
    NOTE="muCLP translations of TimeSolver's examples (timed automata and predicate equation systems), generated by script/timesolver2muclp.py"
    ;;
  muclp-mcrl2-tests | muclp-merc-pbes | muclp-mcrl2-models | muclp-pbes-artifacts)
    # More muCLP translations of published PBESs by the same generator (script/gen_muclp_pbes.sh), each name compared
    # with script/fetch/<name>.pinned, which also lists the inputs the translator refuses (functions as values, bags,
    # sets over infinite sorts) or a size limit leaves out, so the entry passes when the set is as pinned.
    # muclp-mcrl2-tests: the textual PBESs of mCRL2's tests/regression (Boost licence), and muclp-merc-pbes: the
    # textual PBESs of MERCorg/benchmarks-pbes (Boost licence) need no other tool and are in `all`.  muclp-mcrl2-models:
    # PBESs mCRL2 makes from the specifications and formulas of its own examples/ and tests/regression/;
    # muclp-pbes-artifacts: from the published artifacts of PBES papers (Zenodo, GitHub; script/fetch/
    # muclp-pbes-artifacts.sources names each with its licence).  Those two need mCRL2's tools (MCRL2_BIN or PATH) and
    # are not in `all`; the names script/fetch/muclp-pbes-artifacts.versions lists also need the older mCRL2 release
    # it names, in MCRL2_RELEASES/<release>/bin (an artifact's 2018-2021 specification or formula that the current
    # release no longer type-checks).
    DEST="benchmarks/muCLP/${1#muclp-}"
    KIND=generate
    GEN=script/gen_muclp_pbes.sh
    GENARGS="${1#muclp-}"
    NOTE="muCLP translations of the PBESs of ${1#muclp-}, generated by script/pbes2muclp.py"
    ;;
  fse2022-t2)
    # The FSE 2022 termination-bug C programs (directory benchmark/ of the submodule benchmarks/upstream/fse2022-termination)
    # as T2 transition systems, translated by CoAR's Athena route as for termcomp-t2, under three readings of C's
    # integers: DEST/C_Mod (wrapping modulo 2^width, signed included) and DEST/C_BV (bit-vectors, signed overflow
    # wrapping) keep the authors' _T/_NT labels' meaning, DEST/C (mathematical integers) is the control.
    # script/gen_fse2022_t2.sh runs script/gen_termcomp_t2.sh once per reading; each set has its MANIFEST.tsv and is
    # compared with script/fetch/fse2022-t2.<set>.pinned.  It replaces the T2 files the repository tracked under
    # benchmarks/LTS/fse2022, written by the earlier llvm2kittel pipeline (none of them is kept).  Needs Docker and an 8 GB image, so it is not in `materialised`.
    DEST="benchmarks/LTS/termination/fse2022_llvm2lts"
    SUB="benchmarks/upstream/fse2022-termination"
    KIND=generate
    GEN=script/gen_fse2022_t2.sh
    NOTE="FSE 2022 C programs as T2 under three integer readings, generated by CoAR's Athena route in a Docker image"
    ;;
  termcomp-t2-assumed | fse2022-t2-floats-havoc)
    # The few programs of termcomp-t2 and fse2022-t2 that the Athena route translates only under a field that assumes
    # something of the program or over-approximates it (termcomp: external_calls External_no_effect with floats
    # Floats_havoc, memory Assumed_safe; fse2022: floats Floats_havoc), each in a set of its own, so the generators'
    # defaults and the main sets stay as they are.  script/gen_assumed_t2.sh names the programs and the fields of each
    # group; DEST/<group or set>/MANIFEST.tsv and, where the configuration assumed something of the library,
    # ASSUMPTIONS.tsv; compared with script/fetch/termcomp-t2.<group>.pinned and
    # script/fetch/fse2022-t2-floats-havoc.<set>.pinned.  They replace benchmarks/LTS/termination/term-comp_kept, T2
    # files of an earlier pipeline.  Needs Docker and an 8 GB image, so it is not in `materialised`.
    if [ "$1" = termcomp-t2-assumed ]; then
      DEST="benchmarks/LTS/termination/term-comp_llvm2lts_assumed"; SUB="benchmarks/upstream/term-comp"; GENARGS=termcomp
    else
      DEST="benchmarks/LTS/termination/fse2022_llvm2lts_floats_havoc"; SUB="benchmarks/upstream/fse2022-termination"; GENARGS=fse2022
    fi
    KIND=generate
    GEN=script/gen_assumed_t2.sh
    NOTE="the $GENARGS programs translated only under an assumption or over-approximation, generated by CoAR's Athena route in a Docker image"
    ;;
  termcomp-direct-muclp | fse2022-direct-muclp | cav2018term-direct-muclp | fse2026-direct-muclp)
    # Every program of termcomp-t2, fse2022-t2, cav2018term-t2 and fse2026-t2 as a muCLP problem by the Athena route's
    # direct translation, which keeps calls as calls (a least-fixpoint termination predicate and a greatest-fixpoint
    # return-value predicate per function), so a program has a muCLP form beside its T2 form, and a muCLP form alone
    # where llvm2lts refuses a recursion other than a tail call (a T2 file has no call stack).  termcomp and fse2026
    # under termCOMP's C reading, cav2018term with every value from outside the program unbounded (as its T2 form, for
    # the comparison it serves), fse2022 under its C, C_Mod and C_BV readings (C_BV's problems are over bit-vector
    # sorts).  script/gen_direct_muclp.sh names the programs and the fields; DEST(/<set>)/MANIFEST.tsv
    # lists every program with its outcome (a refusal with main.exe's reason), compared with
    # script/fetch/<name>.pinned and script/fetch/fse2022-direct-muclp.<set>.pinned.  Solve with -p muclp.  Needs
    # Docker and an 8 GB image, so it is not in `materialised`.
    GENARGS=${1%-direct-muclp}
    case $GENARGS in
      termcomp) DEST="benchmarks/muCLP/termination/term-comp_direct"; SUB="benchmarks/upstream/term-comp" ;;
      fse2022) DEST="benchmarks/muCLP/termination/fse2022_direct"; SUB="benchmarks/upstream/fse2022-termination" ;;
      cav2018term) DEST="benchmarks/muCLP/termination/cav2018term_direct"; SUB="benchmarks/upstream/aeval" ;;
      fse2026) DEST="benchmarks/muCLP/termination/fse2026_direct" ;;
    esac
    KIND=generate
    GEN=script/gen_direct_muclp.sh
    NOTE="the $GENARGS programs as muCLP by the direct route of CoAR's Athena, generated in a Docker image"
    ;;
  rcaml-dq)
    # The dependency-quantified instances RCaml's universal-interface encoding of predicate polymorphism prints for the
    # OCaml programs of this tree, each in the corpus of its class (benchmarks/DQpCSP/rcaml_generated and this DEST),
    # labelled sat, unsat or unlabelled only from evidence about the instance, with the generator's manifest in DEST.
    # Unlike the other generated corpora these are TRACKED, as a cache: a label costs an RCaml and a PCSat run per
    # program (about an hour on four lanes for the whole set) and PCSat's answers move between runs, so this target
    # regenerates only an absent cache: DEST holds a tracked README, so the target runs only after both directories
    # are removed (git checkout brings the READMEs back).  script/gen_rcaml_dq.sh also takes PROGRAMS= to relabel some
    # programs in place, and script/check_rcaml_dq_cache.sh says, from the cheap dump alone, which instances are
    # stale.  Needs main.exe built.
    DEST="benchmarks/DQpfwCSP/rcaml_generated"
    KIND=generate
    GEN=script/gen_rcaml_dq.sh
    NOTE="RCaml's universal-interface DQ instances, labelled, generated by script/gen_rcaml_dq.sh (tracked cache)"
    ;;
  dqpfwcsp-rule)
    # The dependency-quantified contract-synthesis instances whose verdicts come from a proved judgement rule rather
    # than a hand proof per file: script/dqpcsp_gen.py --default writes them (agreement for k = 2..6 in four shapes,
    # relay for k = 2..4 and r = 1..3; 29 files) and the manifest pins each output's sha256, so a generator change
    # that alters a file is reported here.  The tree tracked them until 2026-11-11; every pin is the tracked copy's.
    # Needs python3 only, so it is in `materialised`.
    DEST="benchmarks/DQpfwCSP/rule_generated"
    KIND=generate
    GEN=script/dqpcsp_gen.py
    GENARGS="--default --out"
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="DQpfwCSP judgement-rule instances, generated by script/dqpcsp_gen.py --default"
    ;;
  aaai23-games)
    # The thirteen games of Faella and Parlato, Reachability Games Modulo Theories with a Bounded Safety Player, AAAI 2023
    # (Tables 1 and 2 and Example 3: Cinderella-Stepmother at six capacities, Nim at six initial heaps, the thermostat),
    # nineteen files since the six Nim games are also written with total SAFE moves (nim_total_*), written from the paper's text
    # as universal CHC in the shape of its Figure 1 by script/gen_aaai23_games.py (the paper ships no files).  The
    # manifest pins each output's sha256.  Needs python3 only, so it is in `materialised`.
    DEST="benchmarks/UCHC/aaai2023_games"
    KIND=generate
    GEN=script/gen_aaai23_games.py
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="AAAI 2023 games (Cinderella-Stepmother, Nim), generated by script/gen_aaai23_games.py"
    ;;
  polynomial-reach-games-muclp | polynomial-reach-games-uchc)
    # The polynomial reachability games of Chatterjee, Kafshdar Goharshady, Karrabi, Seeliger and Zikelic, Automated
    # Approach for Solving Infinite-state Polynomial Reachability Games, IJCAI 2026 (Cinderella-Stepmother at five
    # capacities with the classical and the non-linear pour, the faulty mixing robot under two readings), written from
    # the paper's text as muCLP and as universal CHC by script/gen_polynomial_reach_games.py (the paper ships no files;
    # the generator's docstring states every choice the text leaves open).  One entry per form, since an entry owns one
    # directory: the manifest's extra-file check and the generation cache both read DEST only.  Each manifest pins the
    # 12 outputs; they are the files the repository tracked until 2026-11-25.  Needs python3 only, so both are in
    # `materialised`.
    case $1 in
    polynomial-reach-games-muclp) DEST="benchmarks/muCLP/polynomial_reach_games"; GENARGS="--hes" ;;
    polynomial-reach-games-uchc) DEST="benchmarks/UCHC/polynomial_reach_games"; GENARGS="--uchc" ;;
    esac
    KIND=generate
    GEN=script/gen_polynomial_reach_games.py
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="IJCAI 2026 polynomial reachability games (${GENARGS#--} form), generated by script/gen_polynomial_reach_games.py"
    ;;
  popl14-games)
    # The nine games of Table 1 of Beyene, Chaudhuri, Popeea and Rybalchenko, A constraint-based approach to solving
    # games on infinite graphs, POPL 2014, rebuilt from the authors' ConSynth inputs (ehsf/popl14/old/g1..g9 of the
    # copy in stanlysamuel/gensys, branch gensys-ltl, 1c80c45f; no licence stated, so neither inputs nor outputs are
    # shipped) by script/gen_popl14_games.py, which downloads the nine sources (checked against
    # script/fetch/consynth.manifest), drops the strategy templates by the rule its header states per game, and writes
    # the ECHC, UCHC, muCLP and pfwnCSP forms to benchmarks/<class>/popl2014_games_gen/.  The manifest pins all 24
    # outputs and STATUS.tsv; DEST is the ECHC directory, so the extra-file check reads that one.  Needs python3 and
    # the network once.  Not in `materialised` (it downloads from a repository without a licence).
    DEST="benchmarks/ECHC/popl2014_games_gen"
    KIND=generate
    GEN=script/gen_popl14_games.py
    GENARGS="--fetch"
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="POPL 2014 games from the authors' ConSynth inputs, generated by script/gen_popl14_games.py"
    ;;
  cav2018term-t2)
    # The C termination programs of cav2018term (above) as T2 transition systems, translated by CoAR's Athena route as
    # for termcomp-t2 with integers without a range but every value from outside the program unbounded (nondet_range
    # Unconstrained, the reading of the llvm2kittel files it replaces), by script/gen_cav2018term_t2.sh, which
    # materialises and verifies cav2018term first.  DEST/MANIFEST.tsv records the CoAR commit, the image and every
    # tool's version and each program's outcome; every output is compared with script/fetch/cav2018term-t2.pinned.
    # It replaces the T2 files the repository tracked under benchmarks/LTS/cav2018term, written by llvm2kittel in 2020
    # (none of them is kept).  Needs Docker and an 8 GB image, so it is not in `materialised`.
    DEST="benchmarks/LTS/termination/cav2018term_llvm2lts"
    SUB="benchmarks/upstream/aeval"
    KIND=generate
    GEN=script/gen_cav2018term_t2.sh
    NOTE="CAV 2018 termination C programs as T2, generated by CoAR's Athena route in a Docker image"
    ;;
  aeval-nonterm-t2 | anant-dynamite-t2 | svcomp-nonterm-t2 | rers2018-icse23-t2)
    # The C non-termination programs of aeval-nonterm and anant-dynamite (above) as T2 transition systems, translated
    # by CoAR's Athena route as for termcomp-t2 and under the same reading (integers without a range, a value from
    # outside the program of its C type's range), by script/gen_c_nonterm_t2.sh, which materialises and verifies the C
    # programs first.  DEST/MANIFEST.tsv records the CoAR commit, the image and every tool's version and each
    # program's outcome; every output is compared with script/fetch/<target>.pinned.  Needs Docker and an 8 GB image,
    # so it is not in `materialised`.
    case $1 in
    aeval-nonterm-t2) DEST="benchmarks/LTS/termination/aeval-nonterm_llvm2lts"; SUB="benchmarks/upstream/aeval" ;;
    anant-dynamite-t2) DEST="benchmarks/LTS/termination/anant-dynamite_llvm2lts" ;;
    svcomp-nonterm-t2) DEST="benchmarks/LTS/termination/svcomp-nonterm_llvm2lts"; SUB="benchmarks/upstream/sv-comp"; SUBSPARSE=$SVCOMP_SPARSE ;;
    rers2018-icse23-t2) DEST="benchmarks/LTS/termination/rers2018-icse23_llvm2lts"; SUB="benchmarks/upstream/sv-comp"; SUBSPARSE=$SVCOMP_SPARSE ;;
    esac
    KIND=generate
    GEN=script/gen_c_nonterm_t2.sh
    GENARGS=${1%-t2}
    NOTE="${1%-t2} C non-termination programs as T2, generated by CoAR's Athena route in a Docker image"
    ;;
  fse2026-t2)
    # The C termination program of benchmarks/C/termination/fse2026 (tracked) as a T2 transition system, translated by
    # CoAR's Athena route as for termcomp-t2 and under the same reading (integers without a range), by
    # script/gen_fse2026_t2.sh.  DEST/MANIFEST.tsv records the CoAR commit, the image and every tool's version; the
    # output is compared with script/fetch/fse2026-t2.pinned.  It replaces the T2 file the repository tracked as
    # benchmarks/LTS/termination/fse2026/fig3a.t2, written by an earlier version of the same route.  Needs Docker and
    # an 8 GB image, so it is not in `materialised`.
    DEST="benchmarks/LTS/termination/fse2026_llvm2lts"
    KIND=generate
    GEN=script/gen_fse2026_t2.sh
    NOTE="FSE 2026 example C program as T2, generated by CoAR's Athena route in a Docker image"
    ;;
  adtrem)
    # The journal version of the same suite (J. Log. Comput. 32(2), 2022): 251 problems, 168 valid
    # properties and 83 invalid ones (the file names starting unsat- or dunsat-), in the same four
    # forms.  It revises 36 of the 169 earlier CHC-source problems and drops one (leon/heap-goal11),
    # so it is a different corpus rather than an update, and it is fetched beside the old one.
    # Its CHC-source half is also the CHC-COMP benchmark set github.com/chc-comp/ADTRem, which is
    # the submodule benchmarks/CHC/ADTRem: the same 251 files with every '-' removed from the
    # identifiers (an injective renaming in each file), which is what the sweeps read.  The archive
    # carries macOS AppleDouble files (._*) and .DS_Store beside the problems.
    DEST="benchmarks/CHC/ADTs/ADTRem-JLC-benchmarks"
    URL="https://fmlab.unich.it/adtrem/ADTRem-JLC-benchmarks.tgz"
    SHA256=15483fc9d4bc8c46b06e858bd995f0210a500a7a30734c08a38df1a631ab1e9d
    KIND=tgz
    NOTE="ADTRem supplementary material (journal version, 251 problems)"
    ;;
  sprouta)
    # Sprout(A) (PLDI 2026 artifact): the protocols and the evaluation scripts, which exist only inside
    # the artifact's Docker image, a 2.7 GB tar in the record.  The image is read as a stream and never
    # stored: script/fetch/docker_stream_extract.py keeps the image's /home/opam/sprout/examples/ and the
    # top-level files of /home/opam/sprout/query-generator/ (the scripts and table templates), applying
    # the layers in the image's order, and checks the md5 Zenodo publishes for the tar.  The generator's
    # sources are the record's source.zip (script/gen_sprouta_hes.sh --build).  Not in `materialised`
    # because of the download's size.  Set SPROUTA_LISTING=FILE to also write the image's file list.
    DEST="benchmarks/upstream/sprouta"
    URL="https://zenodo.org/api/records/19600644/files/sprout-a.tar/content"
    MD5=ee1cae85c16b587d05556dd6267cfa85
    SIZE=2721127936
    DSPREFIX=home/opam/sprout/
    DSTAKE="examples/ query-generator/[^/]+\$"
    KIND=docker_stream
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Sprout(A) protocols from the PLDI'26 artifact's Docker image, Zenodo record 19600644, streamed"
    ;;
  hyhorn)
    # HyHorn (Itzhaky, Shoham, Vizel, ESOP 2024) and its benchmark suite, which exist only inside the artifact's
    # Docker image, a gzip-compressed `docker save` of 251 MB in Zenodo record 10449234 (CC-BY-4.0).  Streamed like
    # sprouta: the image's /hyhorn/ is kept without lib/pdsc/ (the bundled Pdsc checkout with its .git and a
    # thesis PDF), i.e. the specifications (benchmarks/*.py and the Pdsc comparator CHC files benchmarks/pdsc/),
    # HyHorn's own sources and its library.  Nothing is run: script/hyhorn_to_pcsp.py reads the specifications
    # as Python syntax trees and writes CoAR pCSP files (default benchmarks/upstream/hyhorn-pcsp/).
    DEST="benchmarks/upstream/hyhorn"
    URL="https://zenodo.org/api/records/10449234/files/hyhorn-docker-x64.tgz/content"
    MD5=c6b87b7c9bd77f7816be640b4d9eefbe
    SIZE=251131358
    DSPREFIX=hyhorn/
    DSTAKE="benchmarks/ hyhorn/ lib/[^/]+\$ [^/]+\$"
    DSGZIP=1
    KIND=docker_stream
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="HyHorn's sources and suite from the ESOP'24 artifact's Docker image, Zenodo record 10449234, streamed"
    ;;
  sc2016-gbd)
    # 180 CNF instances of SAT Competition 2016 (crafted track: Heule's Schur colourings, Elffers's
    # relativized pigeonhole rphp4/rphp5, fixedbandwidth; random track: fla- planted 3-SAT and unif-k5),
    # the copy of benchmarks/SAT/small that the Global Benchmark Database (benchmark-database.de) holds.
    # The competition's own archives (crafted16.zip, RandomSat.zip) are no longer served, so each file is
    # fetched by its GBD instance hash -- the md5 of its clause tokens, comments and the p line left out --
    # which names the content, not a download.  GBD serves the clauses without the comment lines;
    # the patch puts back the generators' comment headers and a trailing blank line, so every file is
    # byte-identical to the copy this repository tracked (the manifest's sha256).
    DEST="benchmarks/SAT/sc2016"
    URL="https://benchmark-database.de/file/%s?context=cnf"
    KIND=gbd_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    PATCH="$MANIFESTS/$1.patch"
    NOTE="SAT Competition 2016 crafted/random CNFs, from the Global Benchmark Database by hash, patched"
    ;;
  horsat-exp)
    # The benchmark suite of Broadbent and Kobayashi, Saturation-Based Model Checking of Higher-Order
    # Recursion Schemes, CSL 2013 (TRecS/HorSat format; from TRecS's and TravMC's examples), as the
    # HorSat page serves it.  The archive's selected/ is placed at the destination.
    DEST="benchmarks/HORS/koba"
    URL="https://www-kb.is.s.u-tokyo.ac.jp/~koba/horsat/exp.zip"
    SHA256=cf2476765a9e5c8bc0a5b41f88d0e3631135070eb6f102f4bb1a79a6336fee61
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="HorSat (CSL 2013) benchmark suite, exp.zip of Kobayashi's HorSat page"
    ;;
  horsat2-benchmark)
    # The second HorSat2 example archive (from-aplas2014/ and new/), as the HorSat2 page serves it.
    DEST="benchmarks/HORS/koba2"
    URL="https://www-kb.is.s.u-tokyo.ac.jp/~koba/horsat2/benchmark.zip"
    SHA256=b0f8772b1bf272d89596c152e1083623ce2ea0acc293db066fea5880fca0e277
    KIND=zip_manifest
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="HorSat2 examples, benchmark.zip of Kobayashi's HorSat2 page"
    ;;
  dqbf-sic)
    # The DQBF benchmarks collected for Sic's DQBDD (jurajsic/DQBFbenchmarks): benchmarks/ holds the
    # original DQDIMACS instances, their HQSpre-preprocessed versions and a test set.  The repository states
    # no licence, so it is fetched and never shipped.  A git source is pinned by its commit, which also
    # pins the content; the clone is kept, so --verify checks the commit and a clean tree.
    DEST="benchmarks/QSAT/DQBFbenchmarks"
    URL="https://github.com/jurajsic/DQBFbenchmarks.git"
    COMMIT=67df966f0da4d53753a54c57de58087afb781631
    SPARSE="/benchmarks/ /README.md"
    KIND=git_pinned
    NOTE="DQBF benchmarks (DQDIMACS) of jurajsic/DQBFbenchmarks, benchmarks/ only, pinned commit"
    ;;
  synthetic-qbf)
    # Rabe's generated QBF families (MarkusRabe/synthetic_qbf_formulas: QDIMACS, QAIGER and DIMACS),
    # the whole repository at a pinned commit.
    DEST="benchmarks/QSAT/synthetic_qbf_formulas"
    URL="https://github.com/MarkusRabe/synthetic_qbf_formulas.git"
    COMMIT=1aa5df37ffa58b1bb89b1760ee105ee2142d96d8
    KIND=git_pinned
    NOTE="synthetic QBF formulas of MarkusRabe/synthetic_qbf_formulas, pinned commit"
    ;;
  pric3-cav20)
    # PrIC3's PRISM models (moves-rwth/PrIC3, Benchmarks_CAV/: Batz, Junges, Kaminski, Katoen, Matheja and
    # Schröer, CAV 2020, Table 1), the set LT-PDR (CAV 2022) and AdjointPDR (CAV 2023) also evaluate on.  The
    # repository states no licence, so it is fetched and never shipped; only the model directory is checked
    # out.  script/gen_pric3_qhes.py translates the models into stochastic Horn clause problems.
    DEST="benchmarks/QFL/bounds/pric3-cav20"
    URL="https://github.com/moves-rwth/PrIC3.git"
    COMMIT=2313b6cd2cd70871fb1b3ca78d6dbeb0f5976c7d
    SPARSE="/Benchmarks_CAV/"
    KIND=git_pinned
    NOTE="PrIC3 CAV 2020 PRISM models (Benchmarks_CAV/) of moves-rwth/PrIC3, pinned commit"
    ;;
  qvbs-mdp)
    # Three models of the Quantitative Verification Benchmark Set (Hartmanns, Klauck, Parker, Quatmann and
    # Ruijters, TACAS 2019; ahartmanns/qcomp, data under CC-BY 4.0 per its README) that AdjointPDR (Kori et al.,
    # CAV 2023, Tables 1-2) evaluates on: the MDPs cdrive.2.jani (CDrive2, 38 states) and tireworld.17.jani
    # (TireWorld, 8,670 states), and the DTMC haddad-monmege.pm.  Only those files (and the README stating the
    # licence) are checked out.  script/gen_qvbs_qhes.py translates them into stochastic Horn clause problems.
    DEST="benchmarks/QFL/bounds/qvbs-mdp"
    URL="https://github.com/ahartmanns/qcomp.git"
    COMMIT=a96cf379885c0a160a552a8fe0de417e2b55b161
    SPARSE="/README.md /benchmarks/mdp/cdrive/cdrive.2.jani /benchmarks/mdp/cdrive/index.json /benchmarks/mdp/tireworld/tireworld.17.jani /benchmarks/mdp/tireworld/index.json /benchmarks/dtmc/haddad-monmege/haddad-monmege.pm /benchmarks/dtmc/haddad-monmege/haddad-monmege.prctl /benchmarks/dtmc/haddad-monmege/index.json"
    KIND=git_pinned
    NOTE="QVBS models cdrive.2, tireworld.17 and haddad-monmege of ahartmanns/qcomp (CC-BY 4.0), pinned commit"
    ;;
  # --- begin: GenSys games and Lustre realizability contracts (corpora-r98res-1110) ---
  gensys)
    # The game sources of GenSys (Samuel, D'Souza and Komondoor, ESEC/FSE 2021) and GenSys-LTL (the same authors,
    # ASE 2023), github.com/stanlysamuel/gensys, MIT licence: 27 games of branch gensys-ltl and 9 of branch main,
    # with each commit's LICENSE, read blob by blob.  The files are Python programs calling GenSys's fixpoint
    # engine; script/gen_gensys_hes.py reads them (with `ast`, never executing them), writes issy games with
    # script/gensys_to_issy.py and makes the .hes inputs with the pinned issy (script/gen_issy_hes.py).
    DEST="benchmarks/upstream/gensys"
    URL="https://github.com/stanlysamuel/gensys.git"
    COMMIT="1c80c45f34a8462d7e93de68daebec7140d5ee62 4fbb2c1a1719f353240ae1f5c4efbb42c2c83b57"
    KIND=git_blobs
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="GenSys (FSE 2021) and GenSys-LTL (ASE 2023) game sources of stanlysamuel/gensys (MIT), pinned commits"
    ;;
  lustre-contracts)
    # The JKind Lustre assume-guarantee contracts of Katis et al., Validity-Guided Synthesis of Reactive Systems
    # from Assume-Guarantee Contracts (TACAS 2018), with the later additions of the same repository: every .lus
    # of github.com/andreaskatis/synthesis-benchmarks (174).  The repository states no licence, so it is fetched
    # and never shipped.  script/gen_lustre_hes.py translates each contract's realizability question to muCLP.
    DEST="benchmarks/upstream/lustre-contracts"
    URL="https://github.com/andreaskatis/synthesis-benchmarks.git"
    COMMIT=5d8a62418a0f5a2feaff2a8df8b02a9792c23c63
    SPARSE="/aevalbug/ /experimental/ /fixpoint_only/ /nondet/ /not_working/ /other/ /smaccm/ /unrealizable/ /verification/"
    KIND=git_sparse_patch
    MANIFEST="$MANIFESTS/$1.manifest"
    NOTE="Katis et al. TACAS 2018 Lustre realizability contracts (andreaskatis/synthesis-benchmarks, no licence), pinned commit"
    ;;
  # --- end: GenSys games and Lustre realizability contracts ---
  # --- begin: converted sets of the probabilistic corpora, and cav2015ltl's mu-calculus specifications (benchauto-1122) ---
  # Each runs one of this repository's converters on the corpus (or corpora) its first GENARGS word names, through
  # script/fetch/convert.sh, which places the sources first; the manifest pins every file the converter writes, so a
  # converter change that alters an output is reported here, as for every other generated set.  The sources state their
  # licences in their own entries above; like them, the outputs are never shipped.  Needs python3 only; mrwth-pgcl,
  # amber-pgcl, absynth-pgcl and koat-prob-pgcl need Python 3.8 or later (PYTHON=... names one; their manifests were
  # pinned under 3.10, as was qvbs-dtmc-qhes's, whose converter runs in about 8 minutes).  An entry without a manifest
  # file is made unchecked.
  sar-oopsla25-pgcl | mrwth-pgcl | amber-pgcl | absynth-pgcl | exist-pgcl | koat-prob-pgcl | lazylexrsm-qhes | \
  acn-popl18-qhes | takisaka-toplas21-qhes | takisaka-toplas21-requires | qvbs-dtmc-qhes | astnar-qhfl | \
  pric3-cav20-qhes | qvbs-mdp-qhes | cav2015ltl-mucal)
    KIND=generate
    GEN=script/fetch/convert.sh
    [ -f "$MANIFESTS/$1.manifest" ] && MANIFEST="$MANIFESTS/$1.manifest"
    local P=benchmarks/pGCL/bounds Q=benchmarks/QFL
    case $1 in
    sar-oopsla25-pgcl) DEST=$P/sar-oopsla25
      GENARGS="sar-oopsla25 script/gen_sar_pgcl.py $P/sar-oopsla25-src @OUT"
      NOTE="SAR OOPSLA 2025 threshold tasks as pGCL bound queries (script/gen_sar_pgcl.py)" ;;
    mrwth-pgcl) DEST=$P/mrwth
      GENARGS="cegispro2-tacas23,caesar-pgcl script/gen_mrwth_pgcl.py $P/cegispro2-src $P/caesar-src @OUT"
      NOTE="cegispro2's and Caesar's pGCL benchmarks as bound queries (script/gen_mrwth_pgcl.py)" ;;
    amber-pgcl | absynth-pgcl | exist-pgcl | koat-prob-pgcl)
      local m=${1%-pgcl} s=""
      case $m in amber) s=amber-termination ;; absynth) s=absynth-pldi18 ;; exist) s=exist-cav22 ;; koat-prob) s=koat-prob-tacas21 ;; esac
      DEST=$P/$m
      GENARGS="$s script/gen_probprog_pgcl.py ${m%-prob} $P/$m-src @OUT"
      NOTE="$m's programs whose question is a bound, as pGCL queries (script/gen_probprog_pgcl.py ${m%-prob})" ;;
    lazylexrsm-qhes) DEST=$Q/termination/lazylexrsm
      GENARGS="lazylexrsm script/gen_lexrsm_qhes.py $Q/termination/lazylexrsm-src @OUT"
      NOTE="LazyLexRSM (CAV 2024) programs as QFL almost-sure termination questions (script/gen_lexrsm_qhes.py)" ;;
    acn-popl18-qhes) DEST=$Q/termination/acn-popl18
      GENARGS="acn-popl18 script/gen_lexrsm_qhes.py --source acn $Q/termination/acn-popl18-src @OUT"
      NOTE="Agrawal-Chatterjee-Novotny POPL 2018 examples as QFL questions (script/gen_lexrsm_qhes.py --source acn)" ;;
    takisaka-toplas21-qhes) DEST=$Q/bounds/takisaka-toplas21
      GENARGS="takisaka-toplas21 script/gen_takisaka_qhes.py $Q/bounds/takisaka-toplas21-src @OUT"
      NOTE="Takisaka et al. TOPLAS 2021 models as QFL bound questions (script/gen_takisaka_qhes.py)" ;;
    takisaka-toplas21-requires) DEST=$Q/bounds/takisaka-toplas21-requires
      GENARGS="takisaka-toplas21 script/gen_takisaka_qhes.py --requires $Q/bounds/takisaka-toplas21-src @OUT"
      NOTE="the same questions with the models' invariant annotations as domains (script/gen_takisaka_qhes.py --requires)" ;;
    qvbs-dtmc-qhes) DEST=$Q/bounds/qvbs-dtmc
      GENARGS="qvbs-dtmc script/gen_qvbs_dtmc_qhes.py $Q/bounds/qvbs-dtmc-src @OUT"
      NOTE="QVBS DTMC models as stochastic Horn questions (script/gen_qvbs_dtmc_qhes.py)" ;;
    astnar-qhfl) DEST=benchmarks/QHFL/astnar
      GENARGS="astnar-pldi21 script/gen_astnar_qhfl.py benchmarks/QHFL/astnar-src @OUT"
      NOTE="ASTNAR's and LowerBound's terms as QHFL questions (script/gen_astnar_qhfl.py)" ;;
    pric3-cav20-qhes) DEST=$Q/bounds/pric3-cav20-qhes
      GENARGS="pric3-cav20 script/gen_pric3_qhes.py"
      NOTE="PrIC3 CAV 2020 models as stochastic Horn problems (script/gen_pric3_qhes.py, fixed paths)" ;;
    qvbs-mdp-qhes) DEST=$Q/bounds/qvbs-mdp-qhes
      GENARGS="qvbs-mdp script/gen_qvbs_qhes.py"
      NOTE="three QVBS MDP models as stochastic Horn problems (script/gen_qvbs_qhes.py, fixed paths)" ;;
    cav2015ltl-mucal) DEST=benchmarks/LTS/mucal/cav2015ltl
      GENARGS="cav2015ltl script/gen_cav2015ltl_mucal.py benchmarks/C/ltl/cav2015ltl @OUT"
      NOTE="-p ltsmucal specifications for the cav2015ltl corpus (script/gen_cav2015ltl_mucal.py)" ;;
    esac ;;
  # --- end: converted sets of the probabilistic corpora, and cav2015ltl's mu-calculus specifications ---
  c-concurrency-ll | llvm-simple-ll)
    # LLVM IR compiled from the repository's own C reproducers, which sit beside it (and, for six LLVM termination
    # files, in benchmarks/C/termination/simple), by script/gen_ll_from_c.sh with one clang 19 pinned as a Docker image
    # (script/fetch/clang19.Dockerfile: Ubuntu 24.04 by digest, packages from Ubuntu's snapshot archive at a fixed date),
    # so the manifest pins each output's sha256 byte for byte.  The tree tracked these .ll until 2026-11-26; a
    # regeneration with that compiler differs from every tracked copy in debug metadata only (producer string, source
    # directory, header checksums), never in an instruction.  The hand-written IR of benchmarks/LLVM (no C source) stays
    # tracked.  Needs Docker, so it is not in `materialised`.
    KIND=generate
    GEN=script/gen_ll_from_c.sh
    MANIFEST="$MANIFESTS/$1.manifest"
    GENARGS=$MANIFEST
    BESIDE='*.ll'
    case $1 in
    c-concurrency-ll) DEST=benchmarks/C/concurrency
      NOTE="C/concurrency reproducers as LLVM IR (clang 19, -m32)" ;;
    llvm-simple-ll) DEST=benchmarks/LLVM
      NOTE="LLVM/{safety,termination}/simple reproducers as LLVM IR (clang 19)" ;;
    esac ;;
  *) return 1 ;;
  esac
  return 0
}

# Every target, in the order usage lists and `all` fetches them.  One per line, so that two branches that each
# add a target merge as separate lines instead of conflicting on one long list.
# --- begin: GenSys games and Lustre realizability contracts (corpora-r98res-1110) ---
MATERIALISED="$MATERIALISED gensys lustre-contracts"
# DQpfwCSP/rule_generated, generated at fetch since 2026-11-11 (benchtidy-1111)
MATERIALISED="$MATERIALISED dqpfwcsp-rule"
# --- end: GenSys games and Lustre realizability contracts ---
MATERIALISED="$MATERIALISED aeval-nonterm"
MATERIALISED="$MATERIALISED aaai23-games"
MATERIALISED="$MATERIALISED polynomial-reach-games-muclp polynomial-reach-games-uchc"
MATERIALISED="$MATERIALISED t2-cav13ctl"
MATERIALISED="$MATERIALISED verimap-predicate-pairing"
ALL=""
ALL="$ALL $SMTLIB_LOGICS"
ALL="$ALL adtrem"
ALL="$ALL muclp-mcrl2-examples"
ALL="$ALL muclp-mcrl2-tests"
ALL="$ALL muclp-merc-pbes"
ALL="$ALL muclp-timesolver"
ALL="$ALL sprouta"
ALL="$ALL hyhorn"
ALL="$ALL rethfl-aplas2020"
ALL="$ALL linarb-regen"
ALL="$ALL termcomp-t2"
ALL="$ALL fse2022-t2"
ALL="$ALL termcomp-t2-assumed"
ALL="$ALL fse2022-t2-floats-havoc"
ALL="$ALL termcomp-direct-muclp"
ALL="$ALL fse2022-direct-muclp"
ALL="$ALL cav2018term-direct-muclp"
ALL="$ALL fse2026-direct-muclp"
ALL="$ALL cav2018term-t2"
ALL="$ALL fse2026-t2"
ALL="$ALL aeval-nonterm-t2"
ALL="$ALL anant-dynamite-t2"
ALL="$ALL svcomp-nonterm-t2"
ALL="$ALL rers2018-icse23-t2"
ALL="$ALL hors-aaai2025"
ALL="$ALL popl2014-games-uchc-printed"
ALL="$ALL chc-relational-cav2017"
ALL="$ALL qfl-exponential-walks"
ALL="$ALL qfl-assertion-violation-walks"
ALL="$ALL qfl-omega-regular-walks"
ALL="$ALL qfl-pareto-caching"
ALL="$ALL qfl-diabolo"
ALL="$ALL qfl-non-polynomial-certificates"
ALL="$ALL qfl-uniform-sampling"
ALL="$ALL muclp-cav2015ltl"
ALL="$ALL rcaml-dq"
ALL="$ALL popl14-games"
ALL="$ALL fp-svcomp-smt"
ALL="$ALL fp-svcomp-chc"
ALL="$ALL sat-petite"
ALL="$ALL sc2016-gbd"
ALL="$ALL horsat-exp"
ALL="$ALL horsat2-benchmark"
ALL="$ALL dqbf-sic"
ALL="$ALL synthetic-qbf"
ALL="$ALL $MATERIALISED"
ALL="$ALL svcomp-nonterm"
ALL="$ALL c-concurrency-ll"
ALL="$ALL llvm-simple-ll"
ALL="$ALL rers2018-icse23"
ALL="$ALL pric3-cav20"
ALL="$ALL qvbs-mdp"
ALL="$ALL prodigy-pgf"
ALL="$ALL polar-oopsla22"
ALL="$ALL psi-test"
ALL="$ALL amber-termination"
ALL="$ALL absynth-pldi18"
ALL="$ALL ecoimp-examples"
ALL="$ALL koat-prob-tacas21"
ALL="$ALL gubpi-pldi22"
ALL="$ALL qvbs-dtmc"
ALL="$ALL polyqent-experiments"
ALL="$ALL exist-cav22"
ALL="$ALL astnar-pldi21"
# issy-route corpora of the MuStrat evaluation (corpora-nthwit-1110)
ALL="$ALL sweap"
ALL="$ALL temos-pldi22"
ALL="$ALL syntheos-cav25"
ALL="$ALL heim-thesis-rodriguez"
ALL="$ALL heim-thesis-prog"
ALL="$ALL wang21-pldi21"
# converted sets of the probabilistic corpora, each made by its converter from the source entry above (benchauto-1122)
ALL="$ALL sar-oopsla25-pgcl"
ALL="$ALL mrwth-pgcl"
ALL="$ALL amber-pgcl"
ALL="$ALL absynth-pgcl"
ALL="$ALL exist-pgcl"
ALL="$ALL koat-prob-pgcl"
ALL="$ALL lazylexrsm-qhes"
ALL="$ALL acn-popl18-qhes"
ALL="$ALL takisaka-toplas21-qhes"
ALL="$ALL takisaka-toplas21-requires"
ALL="$ALL qvbs-dtmc-qhes"
ALL="$ALL astnar-qhfl"
ALL="$ALL pric3-cav20-qhes"
ALL="$ALL qvbs-mdp-qhes"
ALL="$ALL cav2015ltl-mucal"
ALL="${ALL# }"

# Whether the corpus of the last entry call is placed: DEST holds something, or, for a corpus placed beside tracked
# files (BESIDE), every manifest destination exists.
present() {
  if [ -n "$BESIDE" ]; then
    [ -n "$MANIFEST" ] && [ -f "$MANIFEST" ] || return 1
    local dst
    while IFS=$'\t' read -r _ dst _; do [ -e "$dst" ] || return 1; done < <(manifest_lines)
    return 0
  fi
  [ -d "$DEST" ] && [ -n "$(ls -A "$DEST" 2>/dev/null)" ]
}

# The files of DEST that verify_manifest and the file count weigh: every file and link but NOTES.md, and for a BESIDE
# corpus only the untracked files matching its glob.
dest_files() {
  if [ -n "$BESIDE" ]; then
    comm -23 <(find "$DEST" \( -type f -o -type l \) -name "$BESIDE" | LC_ALL=C sort) \
             <(git ls-files -- "$DEST" | LC_ALL=C sort)
  else
    find "$DEST" \( -type f -o -type l \) ! -path "$DEST/NOTES.md" | LC_ALL=C sort
  fi
}

usage() {
  echo "usage: $0 [--verify] [name ...]"
  echo "  names: $ALL"
  echo "  smtlib       = $SMTLIB_LOGICS"
  echo "  materialised = $MATERIALISED"
  echo
  printf "  %-16s %-42s %s\n" NAME DESTINATION STATE
  for n in $ALL; do
    entry "$n"
    if present; then
      st="present ($(dest_files | wc -l) files)"
    else st="absent"; fi
    printf "  %-16s %-42s %s\n" "$n" "$DEST" "$st"
  done
}

need() {
  command -v "$1" >/dev/null 2>&1 && return 0
  echo "  MISSING TOOL: $1 is needed for this corpus" >&2
  return 1
}

# The inputs of the generated corpus NAME, for script/gen_cache.py: one `kind<TAB>name<TAB>hash` line per input whose
# change can change the output.  Assumes entry NAME has been called.  Read from the repository root; prints nothing
# that depends on the machine, the date or an output, so two checkouts with the same inputs print the same text.
gen_inputs() {
  local n=$1 w s f todo="" seen=" " stems="" uses_main=0 uses_docker=0 bin
  printf 'format\tfetch_benchmarks.sh generate 1\n'
  printf 'entry\t%s\t%s\n' "$n" "$DEST"
  printf 'args\t%s\n' "$GENARGS"
  [ -z "$SUB" ] || printf 'submodule\t%s\t%s\n' "$SUB" "$(git ls-tree HEAD "$SUB" | awk '{print $3}')"
  todo=$GEN
  for w in $GENARGS; do
    if [ -f "$w" ]; then todo="$todo $w"
    elif [ -d "$w" ] && [ -n "$(git ls-files -- "$w" | head -1)" ]; then
      # a tracked directory, by the content of its tracked files; an untracked one is a corpus some fetch entry
      # places, whose pins are its `source` line, and hashing it would make the key depend on whether it is placed
      printf 'dir\t%s\t%s\n' "$w" "$(git ls-files -z -- "$w" | LC_ALL=C sort -z | xargs -0 -r sha256sum |
        sha256sum | cut -d' ' -f1)"
    fi
    # a word naming fetch entries (convert.sh's first argument is a comma-separated list): what pins each
    for s in ${w//,/ }; do
      ( entry "$s" 2>/dev/null || exit 1
        printf 'source\t%s\t%s' "$s" "$(printf '%s|' "$KIND" "$URL" "$SUB" "$COMMIT" "$SHA256" "$RANGE" "$SPARSE" "$MD5" "$SIZE" "$GEN" "$GENARGS" |
          sha256sum | cut -d' ' -f1)"
        for f in "$MANIFEST" "$PATCH"; do [ -n "$f" ] && [ -f "$f" ] && printf '\t%s' "$(sha256sum < "$f" | cut -d' ' -f1)"; done
        [ -z "$SUB" ] || printf '\t%s' "$(git ls-tree HEAD "$SUB" | awk '{print $3}')"
        echo ) || true
    done
  done
  # the generator and every file of script/ or config/ that a scanned file names, and the sibling modules a Python
  # script imports, transitively
  while [ -n "$todo" ]; do
    set -- $todo; f=$1; shift; todo="$*"
    case $seen in *" $f "*) continue ;; esac
    seen="$seen$f "
    # this script is the driver, not a generator: what it pins for a source is the `source` line above
    [ "$f" = script/fetch_benchmarks.sh ] && continue
    printf 'file\t%s\t%s\n' "$f" "$(sha256sum < "$f" | cut -d' ' -f1)"
    grep -q 'main\.exe' "$f" && uses_main=1
    grep -qi 'docker' "$f" && uses_docker=1
    for w in $(grep -oE '(script|config)/[A-Za-z0-9_./-]*[A-Za-z0-9_]' "$f" | LC_ALL=C sort -u); do
      if [ -f "$w" ]; then todo="$todo $w"
      # a name cut short at a variable, as in script/fetch/termcomp-t2.$group.pinned: its stem, for the files below
      else case $w in "$MANIFESTS"/?*) stems="$stems $w" ;; esac
      fi
    done
    case $f in *.py)
      for w in $(sed -nE 's/^(from|import) +([A-Za-z0-9_]+).*/\2/p' "$f" | LC_ALL=C sort -u); do
        [ -f "$(dirname "$f")/$w.py" ] && todo="$todo $(dirname "$f")/$w.py"
      done ;;
    esac
  done
  # every file of script/fetch/ named for this entry (NAME.*) or for a stem a scanned file names (STEM.*): a generator
  # often builds such a name from a variable (script/fetch/muclp-$WHICH.pinned, .pairs, .sources, .versions, or
  # script/fetch/termcomp-t2.$group.pinned), which the scan above cannot see, so without these lines an edited pin or
  # source list still hit the outputs of the old one.  Hashed, not scanned: a pin lists source paths, not generator
  # code.  Left out: the manifest, the notes and the aliases, which this script reads after the corpus is placed and no
  # generator reads; a hit is checked against the manifest instead (generate arm below).  A file already listed is not
  # listed again, so a set whose files were all named keeps its key.
  for f in $(for s in "$MANIFESTS/$n" $stems; do printf '%s\n' "$s".*; done | LC_ALL=C sort -u); do
    [ -f "$f" ] || continue
    case $f in *.manifest | *.notes.md | *.aliases) continue ;; esac
    case $seen in *" $f "*) continue ;; esac
    seen="$seen$f "
    printf 'file\t%s\t%s\n' "$f" "$(sha256sum < "$f" | cut -d' ' -f1)"
  done
  if [ $uses_main = 1 ]; then
    bin=${BIN:-./_build/default/main.exe}
    printf 'binary\tmain.exe\t%s\n' "$([ -f "$bin" ] && sha256sum < "$bin" | cut -d' ' -f1 || echo absent)"
  fi
  if [ $uses_docker = 1 ]; then
    # the image is built from this checkout: its whole tracked tree and its uncommitted changes
    printf 'checkout\t%s\t%s\n' "$(git rev-parse HEAD^{tree})" "$(git diff HEAD | sha256sum | cut -d' ' -f1)"
  fi
}

# Copies script/fetch/<name>.notes.md, when there is one, to DEST/NOTES.md, unless it is already there
# with the same content.  Assumes entry has been called and DEST exists.
install_notes() {
  local src="$MANIFESTS/$1.notes.md"
  [ -f "$src" ] || return 0
  cmp -s "$src" "$DEST/NOTES.md" && return 0
  cp "$src" "$DEST/NOTES.md" || { echo "   FAILED to install $src" >&2; return 1; }
  echo "   installed $src as $DEST/NOTES.md"
}

# The manifest's lines without comments or blank lines.
manifest_lines() { grep -vE '^\s*(#|$)' "$MANIFEST"; }

# Copies each source of script/fetch/<name>.aliases to its alias when the alias is missing, and checks every alias
# against its sha256; with a second argument (check), a missing alias is reported instead of made.  Assumes entry
# has been called and the corpus is placed.
place_aliases() {
  local list="$MANIFESTS/$1.aliases" src dst sum bad=0
  [ -f "$list" ] || return 0
  while IFS=$'\t' read -r src dst sum; do
    if [ ! -e "$dst" ] && [ -n "${2:-}" ]; then
      echo "   alias missing: $dst (a copy of $src)"; bad=1; continue
    elif [ ! -e "$dst" ]; then
      mkdir -p "$(dirname "$dst")" && cp "$src" "$dst" || { echo "   FAILED to copy $src to its alias $dst" >&2; bad=1; continue; }
      echo "   copied $src to its alias $dst"
    fi
    [ "$(sha256sum <"$dst" | cut -d' ' -f1)" = "$sum" ] || { echo "   ALIAS MISMATCH: $dst has not the sha256 $sum" >&2; bad=1; }
  done < <(grep -vE '^\s*(#|$)' "$list")
  return $bad
}

# Every destination of the manifest exists and has the recorded sha256 (a link is followed), and
# DEST holds nothing else.
verify_manifest() {
  [ -n "$MANIFEST" ] || { echo "   no manifest for this corpus; nothing to verify"; return 0; }
  need sha256sum || return 1
  local n bad extra
  n=$(manifest_lines | wc -l)
  bad=$(manifest_lines | awk -F'\t' '{print $3 "  " $2}' | sha256sum --quiet -c - 2>&1 | grep -c 'FAILED')
  extra=$(comm -13 <(manifest_lines | cut -f2 | LC_ALL=C sort) <(dest_files) | wc -l)
  echo "   verified $((n - bad)) of $n files against $MANIFEST; $extra files not in it"
  [ "$bad" -eq 0 ] && [ "$extra" -eq 0 ]
}

# A git_pinned corpus is a clone: it is at the pinned commit and its checkout is unmodified.
verify_git() {
  local have
  have=$(git -C "$DEST" rev-parse HEAD 2>/dev/null)
  if [ "$have" != "$COMMIT" ]; then
    echo "   $DEST is at ${have:-no commit}, expected $COMMIT"; return 1
  fi
  if [ -n "$(git -C "$DEST" status --porcelain 2>/dev/null)" ]; then
    echo "   $DEST is at $COMMIT but its checkout is modified"; return 1
  fi
  echo "   $DEST is a clean checkout of $COMMIT"
}

# Checks the submodule out when it is not, and refuses one at another commit than the gitlink.
ensure_submodule() {
  if [ ! -e "$SUB/.git" ] && [ -n "$SUBSPARSE" ]; then
    # a sparse, blob-less, depth-1 checkout of the gitlink's commit (SUBSPARSE: the paths), as git_pinned does
    local name url want
    name=$(git config -f .gitmodules --get-regexp '^submodule\..*\.path$' | awk -v p="$SUB" '$2 == p { print $1 }')
    url=$(git config -f .gitmodules --get "${name%.path}.url")
    want=$(git ls-files -s -- "$SUB" | awk '{print $2}')
    echo "   checking out $SUBSPARSE of the submodule $SUB at $want (sparse)"
    if ! { [ -n "$url" ] && [ -n "$want" ] && mkdir -p "$SUB" && git init -q "$SUB" && git -C "$SUB" remote add origin "$url" &&
           git -C "$SUB" -c gc.auto=0 fetch -q --filter=blob:none --depth 1 origin "$want" &&
           ( set -f; git -C "$SUB" sparse-checkout set --no-cone $SUBSPARSE ) &&
           git -C "$SUB" -c gc.auto=0 checkout -q FETCH_HEAD; }; then
      echo "   FAILED to check out $SUB sparsely" >&2; return 1
    fi
  elif [ ! -e "$SUB/.git" ]; then
    echo "   checking out the submodule $SUB"
    git submodule update --init "$SUB" || { echo "   FAILED to check out $SUB" >&2; return 1; }
  fi
  local want have
  want=$(git ls-files -s -- "$SUB" | awk '{print $2}')
  have=$(git -C "$SUB" rev-parse HEAD 2>/dev/null)
  if [ "$want" != "$have" ]; then
    echo "   $SUB is at $have, the tree pins $want: run git submodule update $SUB" >&2
    return 1
  fi
}

download() {  # $1 = output file; checks SHA256 when the entry pins one; reads only RANGE when it is set
  local ranged=()
  if [ -n "$RANGE" ]; then
    # --max-filesize refuses a server that ignores the range and answers with the whole file.
    tot=$(( ${RANGE#*-} - ${RANGE%-*} + 1 ))
    ranged=(-r "$RANGE" --max-filesize "$tot")
    echo "   downloading $((tot / 1048576)) MB (bytes $RANGE) from $URL"
  else
    tot=$(curl -sSLI "$URL" 2>/dev/null | awk 'tolower($1)=="content-length:"{print $2}' | tr -d '\r' | tail -1)
    [ -n "${tot:-}" ] && echo "   downloading $((tot / 1048576)) MB from $URL" \
                      || echo "   downloading from $URL"
  fi
  # ${ranged[@]+...}: bash before 4.4 (the EC2 hosts run 4.2) treats an empty array as unset under set -u.
  if ! curl -sSL --fail --retry 3 --retry-delay 5 --retry-all-errors ${ranged[@]+"${ranged[@]}"} -o "$1" "$URL"; then
    echo "   FAILED to download $URL" >&2; return 1
  fi
  if [ -n "$SHA256" ]; then
    got=$(sha256sum "$1" | cut -d' ' -f1)
    if [ "$got" != "$SHA256" ]; then
      echo "   CHECKSUM MISMATCH: $URL has sha256 $got, expected $SHA256" >&2; return 1
    fi
  fi
}

fetch_one() {
  n="$1"
  if ! entry "$n"; then echo "unknown name: $n" >&2; return 1; fi
  echo "== $n  ($NOTE)"
  if present; then
    echo "   already present at $DEST -- left alone.  Delete it first to refetch${BESIDE:+ (its untracked $BESIDE files)}."
    install_notes "$n"
    place_aliases "$n"
    return
  fi
  case $KIND in
  tar_zst_strip2) need zstd || return 1; need tar || return 1; need curl || return 1 ;;
  tgz) need tar || return 1; need curl || return 1 ;;
  zip_manifest) need unzip || return 1; need curl || return 1 ;;
  local_zip_manifest) need unzip || return 1 ;;
  tgz_manifest) need tar || return 1; need curl || return 1; need patch || return 1
    case $URL in *.bz2) need bzip2 || return 1 ;; esac ;;
  copy_patch) need patch || return 1 ;;
  git_sparse_patch) need git || return 1; [ -z "$PATCH" ] || need patch || return 1 ;;
  git_blobs) need git || return 1 ;;
  url_manifest) need curl || return 1 ;;
  docker_stream) need curl || return 1; need python3 || return 1 ;;
  generate) need git || return 1 ;;
  gbd_manifest) need curl || return 1; need xz || return 1; [ -z "$PATCH" ] || need patch || return 1 ;;
  git_pinned) need git || return 1 ;;
  esac
  tmp=$(mktemp -d) || return 1
  trap 'rm -rf "$tmp"' RETURN
  case $KIND in
  tar_zst_strip2)
    download "$tmp/archive" || return 1
    mkdir -p "$DEST" || return 1
    if ! zstd -dc "$tmp/archive" | tar -x -C "$DEST" --strip-components=2; then
      echo "   FAILED to unpack" >&2; return 1
    fi ;;
  tgz)
    download "$tmp/archive" || return 1
    mkdir -p "$DEST" || return 1
    if ! tar -xzf "$tmp/archive" -C "$DEST" --strip-components=1; then
      echo "   FAILED to unpack" >&2; rmdir "$DEST" 2>/dev/null; return 1
    fi ;;
  local_zip_manifest)
    if [ ! -f "$LOCAL_ZIP" ]; then
      echo "   $LOCAL_ZIP is missing: download the replication package's zip by hand from $URL" >&2
      echo "   (the site refuses automated clients) and place it there, or set WANG21_ZIP=<path to the zip>" >&2
      return 1
    fi
    if [ -n "$SIZE" ] && [ "$(stat -c %s "$LOCAL_ZIP")" != "$SIZE" ]; then
      echo "   $LOCAL_ZIP is not $SIZE bytes: not the pinned zip" >&2; return 1
    fi
    # Only the listed members are read, each streamed out of the zip; nothing else of it is unpacked.
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" && unzip -p "$LOCAL_ZIP" "$src" >"$dst" || exit 1
    done || { echo "   FAILED to extract the files from $LOCAL_ZIP" >&2; return 1; } ;;
  zip_manifest)
    download "$tmp/archive" || return 1
    mkdir -p "$tmp/x" && unzip -q "$tmp/archive" -d "$tmp/x" || { echo "   FAILED to unpack" >&2; return 1; }
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" && cp "$tmp/x/$src" "$dst" || exit 1
    done || { echo "   FAILED to place the files" >&2; return 1; } ;;
  tgz_manifest)
    download "$tmp/archive" || return 1
    # tar -xf detects the compression from the archive itself: gzip for most entries, bzip2 for one.
    mkdir -p "$tmp/x" && tar -xf "$tmp/archive" -C "$tmp/x" || { echo "   FAILED to unpack" >&2; return 1; }
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" && cp "$tmp/x/$src" "$dst" || exit 1
    done || { echo "   FAILED to place the files" >&2; return 1; }
    if [ -n "$PATCH" ]; then
      patch -s -d "$DEST" -p1 <"$PATCH" || { echo "   FAILED to apply $PATCH" >&2; return 1; }
    fi ;;
  links)
    ensure_submodule || return 1
    # A relative link, so the checkout can be moved and a worktree reads its own submodule.
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      d=$(dirname "$dst")
      mkdir -p "$d" && ln -s "$(realpath -m --relative-to="$d" "$src")" "$dst" || exit 1
    done || { echo "   FAILED to make the links" >&2; return 1; } ;;
  copy_patch)
    ensure_submodule || return 1
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" && cp "$SUB/$src" "$dst" || exit 1
    done || { echo "   FAILED to copy the files" >&2; return 1; }
    [ -z "$PATCH" ] || patch -s -d "$DEST" -p1 <"$PATCH" || { echo "   FAILED to apply $PATCH" >&2; return 1; } ;;
  git_sparse_patch)
    # Only the pinned commit and only the listed directories' blobs are transferred.
    echo "   fetching $COMMIT of $URL (the listed directories only)"
    if ! { git init -q "$tmp/r" && git -C "$tmp/r" remote add origin "$URL" &&
           git -C "$tmp/r" -c gc.auto=0 fetch -q --filter=blob:none --depth 1 origin "$COMMIT" &&
           git -C "$tmp/r" sparse-checkout set --no-cone $SPARSE &&
           git -C "$tmp/r" -c gc.auto=0 checkout -q FETCH_HEAD; }; then
      echo "   FAILED to fetch $COMMIT of $URL" >&2; return 1
    fi
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" && cp "$tmp/r/$src" "$dst" || exit 1
    done || { echo "   FAILED to copy the files" >&2; return 1; }
    if [ -n "$PATCH" ]; then
      patch -s -d "$DEST" -p1 <"$PATCH" || { echo "   FAILED to apply $PATCH" >&2; return 1; }
    fi ;;
  git_blobs)
    # COMMIT lists one or more commits and a manifest source is <commit>:<path>: each commit is fetched blob-less at
    # depth 1, and only the blobs the manifest names are transferred, when they are read.
    echo "   fetching $COMMIT of $URL (the manifest's files only)"
    git init -q "$tmp/r" && git -C "$tmp/r" remote add origin "$URL" || return 1
    for c in $COMMIT; do
      git -C "$tmp/r" -c gc.auto=0 fetch -q --filter=blob:none --depth 1 origin "$c" ||
        { echo "   FAILED to fetch $c of $URL" >&2; return 1; }
    done
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" && git -C "$tmp/r" cat-file blob "$src" >"$dst" || exit 1
    done || { echo "   FAILED to read the files" >&2; return 1; } ;;
  url_manifest)
    # One download per file: a manifest source is a path relative to URL, a directory of the source's own site.
    # The sha256 check after placing is what decides.
    echo "   downloading $(manifest_lines | wc -l) files from $URL"
    manifest_lines | while IFS=$'\t' read -r src dst _; do
      mkdir -p "$(dirname "$dst")" &&
        curl -sSL --fail --retry 3 --retry-delay 5 --retry-all-errors -o "$dst" "$URL$src" ||
        { echo "   FAILED to fetch $URL$src" >&2; exit 1; }
    done || return 1 ;;
  docker_stream)
    # pipefail: a failed download must fail the step even though the extractor read what came.
    echo "   streaming $((SIZE / 1048576)) MB from $URL (nothing of it is stored)"
    # The --take patterns are regular expressions: split DSTAKE on blanks without expanding them as globs.
    set -f; takes=(); for t in $DSTAKE; do takes+=(--take "$t"); done; set +f
    if ! ( set -o pipefail
           curl -sSL --fail --retry 3 --retry-delay 5 --retry-all-errors "$URL" |
           python3 -I script/fetch/docker_stream_extract.py --prefix "$DSPREFIX" "${takes[@]}" --out "$DEST" \
             ${DSGZIP:+--gunzip} --md5 "$MD5" --size "$SIZE" ${SPROUTA_LISTING:+--listing "$SPROUTA_LISTING"} ); then
      echo "   FAILED to stream or extract $URL" >&2; rm -rf "$DEST.partial"; return 1
    fi ;;
  generate)
    # the generation cache first (see the header); a hit is checked before it is used, and again against the
    # manifest below like a generation (not for a BESIDE corpus: the cache stores and restores a whole DEST, which here holds tracked files too)
    gen_cached=0 gen_replace=
    if [ -z "$BESIDE" ] && [ "${COAR_GEN_CACHE:-}" != off ] && command -v python3 >/dev/null 2>&1; then
      gen_inputs "$n" >"$tmp/gen_inputs.tsv" &&
        python3 -I script/gen_cache.py get "$n" "$tmp/gen_inputs.tsv" "$DEST" && gen_cached=1
      # A hit is checked before it is used: against the manifest when there is one, else by the generator's own
      # check of a placed output against its pin (GEN_CHECK_ONLY=1, for a generator that has that mode).  A refused
      # hit is removed and the set generated afresh, so a manifest edited since the entry was stored (the manifest is
      # not in the key) regenerates instead of failing.
      if [ $gen_cached = 1 ]; then
        if [ -n "$MANIFEST" ]; then
          verify_manifest || gen_cached=refused
        elif grep -q 'GEN_CHECK_ONLY' "$GEN"; then
          GEN_CHECK_ONLY=1 FETCH_ENTRY=$n "$GEN" $GENARGS "$DEST" || gen_cached=refused
        else
          echo "   (no manifest, and $GEN has no GEN_CHECK_ONLY mode: the cached output is not re-checked)"
        fi
        if [ $gen_cached = refused ]; then
          echo "   gen_cache: the hit is refused (it fails its check above); generating afresh" >&2
          rm -rf "$DEST" || return 1
          gen_cached=0 gen_replace=--replace
        fi
      fi
    fi
    if [ $gen_cached = 0 ]; then
      if [ -n "$SUB" ]; then ensure_submodule || return 1; fi
      # GENARGS (unquoted: words) selects what one generator writes, for a generator shared by several entries;
      # FETCH_ENTRY lets a generator name, in what it writes, the entry that regenerates it
      FETCH_ENTRY=$n "$GEN" $GENARGS "$DEST" || { echo "   FAILED to generate $DEST" >&2; return 1; }
    fi ;;
  gbd_manifest)
    # One download per file; URL is a printf pattern taking the GBD hash.  The sha256 check after the
    # patch is what decides; the hash in the URL only selects the file.
    echo "   downloading $(manifest_lines | wc -l) files from $(printf "$URL" '<hash>')"
    manifest_lines | while IFS=$'\t' read -r h dst _; do
      mkdir -p "$(dirname "$dst")" &&
        curl -sSL --fail --retry 3 --retry-delay 5 --retry-all-errors "$(printf "$URL" "$h")" | xz -dc >"$dst" ||
        { echo "   FAILED to fetch $h for $dst" >&2; exit 1; }
    done || return 1
    if [ -n "$PATCH" ]; then
      patch -s -d "$DEST" -p1 <"$PATCH" || { echo "   FAILED to apply $PATCH" >&2; return 1; }
    fi ;;
  git_pinned)
    # The clone stays at DEST (with its .git), so that --verify can compare the commit; SPARSE, when set,
    # limits the checkout to those paths.
    echo "   fetching $COMMIT of $URL${SPARSE:+ (only $SPARSE)}"
    if ! { git init -q "$DEST" && git -C "$DEST" remote add origin "$URL" &&
           git -C "$DEST" -c gc.auto=0 fetch -q --filter=blob:none --depth 1 origin "$COMMIT" &&
           { [ -z "$SPARSE" ] || git -C "$DEST" sparse-checkout set --no-cone $SPARSE; } &&
           git -C "$DEST" -c gc.auto=0 checkout -q FETCH_HEAD; }; then
      echo "   FAILED to fetch $COMMIT of $URL" >&2; return 1
    fi
    echo "   $DEST: $(git -C "$DEST" ls-files | wc -l) files"
    verify_git
    return ;;
  esac
  install_notes "$n" || return 1
  echo "   $DEST: $(dest_files | wc -l) files"
  verify_manifest || return 1
  if [ "$KIND" = generate ] && [ "${gen_cached:-1}" = 0 ] && [ -s "$tmp/gen_inputs.tsv" ]; then
    python3 -I script/gen_cache.py put "$n" "$tmp/gen_inputs.tsv" "$DEST" --note "script/fetch_benchmarks.sh $n at $(git rev-parse --short=10 HEAD)" ${gen_replace:-} ||
      echo "   (the generation cache was not filled)" >&2
  fi
  place_aliases "$n"
}

if [ $# -eq 0 ]; then usage; exit 0; fi

mode=fetch
names=""
for a in "$@"; do
  case $a in
  smtlib) names="$names $SMTLIB_LOGICS" ;;
  materialised) names="$names $MATERIALISED" ;;
  all) names="$names $ALL" ;;
  --verify) mode=verify ;;
  -h | --help) usage; exit 0 ;;
  *) names="$names $a" ;;
  esac
done

fail=0
for n in $names; do
  if [ $mode = verify ]; then
    entry "$n" || { echo "unknown name: $n" >&2; fail=1; continue; }
    echo "== $n"
    [ -d "$DEST" ] || { echo "   absent: $DEST"; fail=1; continue; }
    if [ "$KIND" = git_pinned ]; then verify_git || fail=1; else verify_manifest || fail=1; place_aliases "$n" check || fail=1; fi
  else
    fetch_one "$n" || fail=1
  fi
done
exit $fail
