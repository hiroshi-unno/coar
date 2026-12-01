#!/bin/bash
# Translate a materialised corpus of non-terminating C programs into T2 transition systems with CoAR's Athena route, by
# running script/gen_termcomp_t2.sh on it.  The corpora:
#
#   aeval-nonterm    the aeval repository's c_bench_nonterm (branch term; Fedyukovich, Zhang and Gupta's FreqTerm,
#                    CAV 2018, ships it beside the terminating c_bench_term), 176 programs, materialised with a
#                    one-file patch by script/fetch_benchmarks.sh aeval-nonterm
#   anant-dynamite   Anant's 29 non-linear programs in DynamiTe's C form, script/fetch_benchmarks.sh anant-dynamite
#   rers2018-icse23  the three RERS 2018 programs of Han and He's ICSE 2023 Table III, copied from the sv-comp submodule
#                    by script/fetch_benchmarks.sh rers2018-icse23
#   svcomp-nonterm   SV-COMP's 85 programs of the termination-* directories whose task expects termination false,
#                    copied from the sv-comp submodule by script/fetch_benchmarks.sh svcomp-nonterm
#
#   script/gen_c_nonterm_t2.sh CORPUS [OUT]   generate into OUT (default benchmarks/LTS/termination/CORPUS_llvm2lts,
#                                             which is ignored); script/fetch_benchmarks.sh CORPUS-t2 runs this
#
# Needs what script/gen_termcomp_t2.sh needs (Docker, about 8 GB for the image, a full clone) and the C programs: when
# benchmarks/C/termination/CORPUS is absent it is materialised first, and it is always checked against its manifest
# before anything is translated, so the outputs are known to come from the pinned programs.
#
# THE READING is termCOMP's C reading, gen_termcomp_t2.sh's default: integers without a range, and a value from outside
# the program of its C type's range (nondet_range Type_range).  Its integers are those of the transition systems aeval
# ships beside its C programs (bench_nonterm/, over Int).  Solved with -p ltsterm / ltsnterm.
#
# THE PIN, script/fetch/CORPUS-t2.pinned (tracked): one line per written T2 file, source_path <TAB> sha256 of the
# output, as script/gen_termcomp_t2.sh writes and compares them; PIN_WRITE=FILE writes it instead.  Exit status as
# gen_termcomp_t2.sh's (3: an output differs from the pin).
#
# Settings passed through: JOBS, TIMEOUT, DOCKER, DOCKER_MEMORY, KEEP_WORK, MIN_FREE_GB, IMAGE (an image already
# built, e.g. one script/gen_termcomp_t2.sh built; otherwise coar_athena_t2:<commit> is built), SOURCE_DESC (where
# the materialised programs came from, when the submodule is not a git checkout here).
set -u
export LC_ALL=C
CORPUS=${1:-}
case $CORPUS in
aeval-nonterm)
  TITLE="aeval (FreqTerm, CAV 2018) non-termination C programs as T2 transition systems"
  UPSTREAM=https://github.com/grigoryfedyukovich/aeval
  desc() { echo "benchmarks/C/termination/aeval-nonterm, materialised from the aeval submodule at $(git ls-tree HEAD benchmarks/upstream/aeval | awk '{print $3}') with script/fetch/aeval-nonterm.patch"; } ;;
anant-dynamite)
  TITLE="Anant's non-linear non-termination C programs (DynamiTe's C form) as T2 transition systems"
  UPSTREAM=https://github.com/letonchanh/dynamite
  # the pinned commit is the 40-hex word of the manifest's header
  desc() { echo "benchmarks/C/termination/anant-dynamite, fetched from $UPSTREAM at $(grep -m1 -oE '^#.*\b[0-9a-f]{40}\b' script/fetch/anant-dynamite.manifest | grep -oE '[0-9a-f]{40}')"; } ;;
svcomp-nonterm)
  TITLE="SV-COMP termination tasks expected false (termination-* directories) as T2 transition systems"
  UPSTREAM=https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks
  desc() { echo "benchmarks/C/termination/svcomp-nonterm, copied from the sv-comp submodule at $(git ls-tree HEAD benchmarks/upstream/sv-comp | awk '{print $3}')"; } ;;
rers2018-icse23)
  TITLE="RERS 2018 programs of ICSE 2023's Table III as T2 transition systems"
  UPSTREAM=https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks
  desc() { echo "benchmarks/C/termination/rers2018-icse23, copied from the sv-comp submodule at $(git ls-tree HEAD benchmarks/upstream/sv-comp | awk '{print $3}')"; } ;;
*) echo "usage: script/gen_c_nonterm_t2.sh aeval-nonterm|anant-dynamite|svcomp-nonterm|rers2018-icse23 [OUT]" >&2; exit 2 ;;
esac
OUT=${2:-benchmarks/LTS/termination/${CORPUS}_llvm2lts}
# GEN_CHECK_ONLY=1 generates nothing: it compares an OUT placed earlier with the pin by gen_termcomp_t2.sh's check mode
# (exit 0 agree, 3 differ, 1 no OUT/MANIFEST.tsv); the programs are not materialised.
if [ -n "${GEN_CHECK_ONLY:-}" ]; then PINNED=script/fetch/$CORPUS-t2.pinned exec script/gen_termcomp_t2.sh "$OUT"; fi
SRC=benchmarks/C/termination/$CORPUS
if [ ! -d "$SRC" ]; then
  script/fetch_benchmarks.sh "$CORPUS" || { echo "gen_c_nonterm_t2: cannot materialise $SRC" >&2; exit 1; }
fi
script/fetch_benchmarks.sh --verify "$CORPUS" ||
  { echo "gen_c_nonterm_t2: $SRC differs from script/fetch/$CORPUS.manifest" >&2; exit 1; }
L=$(mktemp "${TMPDIR:-/tmp}/${CORPUS}_list.XXXXXX") || exit 1
trap 'rm -f "$L"' EXIT
(cd "$SRC" && ls -- *.c) | sort > "$L"
[ -s "$L" ] || { echo "gen_c_nonterm_t2: no programs in $SRC" >&2; exit 1; }
SUB=$SRC DIRS=. LIST=$L PINNED=script/fetch/$CORPUS-t2.pinned IMAGE_PREFIX=coar_athena_t2 \
  CFG_FIELDS='"integers": ["Unbounded"], "regions": ["Unbounded_regions"], "hoist": ["Hoisted"], "tail_recursion": ["Accumulated"], "control_flow": ["Simplified"], "wrap_form": ["Wrap_modulo"]' \
  SOURCE_DESC="${SOURCE_DESC:-$(desc)}" TITLE="$TITLE" UPSTREAM="$UPSTREAM" \
  script/gen_termcomp_t2.sh "$OUT"
