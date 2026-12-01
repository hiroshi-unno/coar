#!/bin/bash
# Translate the C termination benchmarks of FreqTerm (Fedyukovich, Zhang and Gupta, CAV 2018: the aeval repository's
# branch term, directory c_bench_term, which
# script/fetch_benchmarks.sh cav2018term places at benchmarks/C/termination/cav2018term with its two-line patch) into T2
# transition systems with CoAR's Athena route, by running script/gen_termcomp_t2.sh on them.
#
#   script/gen_cav2018term_t2.sh [OUT]   generate into OUT (default benchmarks/LTS/termination/cav2018term_llvm2lts, which is
#                                        ignored); script/fetch_benchmarks.sh cav2018term-t2 runs this
#
# Needs what script/gen_termcomp_t2.sh needs (Docker, about 8 GB for the image, a full clone) and the C programs: when
# benchmarks/C/termination/cav2018term is absent it is materialised first (script/fetch_benchmarks.sh cav2018term, which checks
# the aeval submodule out), and it is always checked against its manifest before anything is translated, so the
# outputs are known to come from the pinned programs.
#
# THE READING: integers without a range, and every value the program receives from outside (a __VERIFIER_nondet_T,
# an uninitialised cell, a declared-only function's result) any integer whatever its C type -- Athena's nondet_range
# Unconstrained, llvm2lts's --unbounded-nondet with --nondet-range any -- where gen_termcomp_t2.sh's default gives such
# a value its C type's range (termCOMP's rules).  This set is the one compared with the ICSE 2022 termination paper
# (Xu, Chen, He) and MuVal of CAV 2021, which read the llvm2kittel T2 files of these programs, where every such value is
# an unbounded nondet(), so that the comparison reads the programs as the compared tools did.  The programs'
# terminating loops rely on no overflow.  One set, solved with -p ltsterm / ltsnterm.
#
# THE PIN, script/fetch/cav2018term-t2.pinned (tracked): one line per written T2 file, source_path <TAB> sha256 of the
# output, as script/gen_termcomp_t2.sh writes and compares them; PIN_WRITE=FILE writes it instead.  Exit status as
# gen_termcomp_t2.sh's (3: an output differs from the pin).
#
# Settings passed through: JOBS, TIMEOUT, DOCKER, DOCKER_MEMORY, KEEP_WORK, IMAGE (an image already built, e.g. one
# script/gen_termcomp_t2.sh or script/gen_fse2022_t2.sh built; otherwise coar_athena_t2:<commit> is built).
set -u
export LC_ALL=C
OUT=${1:-benchmarks/LTS/termination/cav2018term_llvm2lts}
# GEN_CHECK_ONLY=1 generates nothing: it compares an OUT placed earlier with the pin by gen_termcomp_t2.sh's check mode
# (exit 0 agree, 3 differ, 1 no OUT/MANIFEST.tsv); the programs are not materialised.
if [ -n "${GEN_CHECK_ONLY:-}" ]; then PINNED=script/fetch/cav2018term-t2.pinned exec script/gen_termcomp_t2.sh "$OUT"; fi
SRC=benchmarks/C/termination/cav2018term
if [ ! -d "$SRC" ]; then
  script/fetch_benchmarks.sh cav2018term || { echo "gen_cav2018term_t2: cannot materialise $SRC" >&2; exit 1; }
fi
script/fetch_benchmarks.sh --verify cav2018term ||
  { echo "gen_cav2018term_t2: $SRC differs from script/fetch/cav2018term.manifest" >&2; exit 1; }
aeval=$(git ls-tree HEAD benchmarks/upstream/aeval | awk '{print $3}')
L=$(mktemp "${TMPDIR:-/tmp}/cav2018term_list.XXXXXX") || exit 1
trap 'rm -f "$L"' EXIT
(cd "$SRC" && ls -- *.c) | sort > "$L"
[ -s "$L" ] || { echo "gen_cav2018term_t2: no programs in $SRC" >&2; exit 1; }
SUB=$SRC DIRS=. LIST=$L PINNED=script/fetch/cav2018term-t2.pinned IMAGE_PREFIX=coar_athena_t2 \
  CFG_FIELDS='"integers": ["Unbounded"], "nondet_range": ["Unconstrained"], "regions": ["Unbounded_regions"], "hoist": ["Hoisted"], "tail_recursion": ["Accumulated"], "control_flow": ["Simplified"], "wrap_form": ["Wrap_modulo"]' \
  SOURCE_DESC="$SRC, materialised from the aeval submodule at ${aeval:-unknown} with script/fetch/cav2018term.patch" \
  TITLE="CAV 2018 (FreqTerm) termination C programs as T2 transition systems" \
  UPSTREAM=https://github.com/grigoryfedyukovich/aeval \
  script/gen_termcomp_t2.sh "$OUT"
