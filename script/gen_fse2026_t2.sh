#!/bin/bash
# Translate the C programs of benchmarks/C/termination/fse2026 (one today, fig3a.c: a non-terminating loop over a
# structure, pointers to pointers and an array, the example the pointer-to-array rewriting was shown on) into T2
# transition systems with CoAR's Athena route, by running script/gen_termcomp_t2.sh on them.
#
#   script/gen_fse2026_t2.sh [OUT]   generate into OUT (default benchmarks/LTS/termination/fse2026_llvm2lts, which is
#                                    ignored); script/fetch_benchmarks.sh fse2026-t2 runs this
#
# Needs what script/gen_termcomp_t2.sh needs (Docker, about 8 GB for the image, a full clone).  The C programs are
# tracked, so nothing is fetched first.
#
# THE READING is termCOMP's C reading, gen_termcomp_t2.sh's default: integers without a range and nondeterministic
# values unbounded, the reading of the termination sets generated the same way.  One set, solved with
# -p ltsterm / ltsnterm.
#
# THE PIN, script/fetch/fse2026-t2.pinned (tracked): one line per written T2 file, source_path <TAB> sha256 of the
# output, as script/gen_termcomp_t2.sh writes and compares them; PIN_WRITE=FILE writes it instead.  Exit status as
# gen_termcomp_t2.sh's (3: an output differs from the pin).
#
# Settings passed through: JOBS, TIMEOUT, DOCKER, DOCKER_MEMORY, KEEP_WORK, MIN_FREE_GB, IMAGE (an image already
# built, e.g. one script/gen_termcomp_t2.sh built; otherwise coar_athena_t2:<commit> is built).
set -u
export LC_ALL=C
OUT=${1:-benchmarks/LTS/termination/fse2026_llvm2lts}
# GEN_CHECK_ONLY=1 generates nothing: it compares an OUT placed earlier with the pin by gen_termcomp_t2.sh's check mode
# (exit 0 agree, 3 differ, 1 no OUT/MANIFEST.tsv); the programs are not materialised.
if [ -n "${GEN_CHECK_ONLY:-}" ]; then PINNED=script/fetch/fse2026-t2.pinned exec script/gen_termcomp_t2.sh "$OUT"; fi
SRC=benchmarks/C/termination/fse2026
[ -d "$SRC" ] || { echo "gen_fse2026_t2: no $SRC (run from the repository root)" >&2; exit 1; }
L=$(mktemp "${TMPDIR:-/tmp}/fse2026_list.XXXXXX") || exit 1
trap 'rm -f "$L"' EXIT
(cd "$SRC" && ls -- *.c) | sort > "$L"
[ -s "$L" ] || { echo "gen_fse2026_t2: no programs in $SRC" >&2; exit 1; }
SUB=$SRC DIRS=. LIST=$L PINNED=script/fetch/fse2026-t2.pinned IMAGE_PREFIX=coar_athena_t2 \
  CFG_FIELDS='"integers": ["Unbounded"], "regions": ["Unbounded_regions"], "hoist": ["Hoisted"], "tail_recursion": ["Accumulated"], "control_flow": ["Simplified"], "wrap_form": ["Wrap_modulo"]' \
  SOURCE_DESC="$SRC, tracked in CoAR at tree $(git rev-parse --short=12 "HEAD:$SRC" 2>/dev/null || echo unknown)" \
  TITLE="FSE 2026 example C program as a T2 transition system" \
  UPSTREAM="CoAR's own tree" \
  script/gen_termcomp_t2.sh "$OUT"
