#!/bin/bash
# Translate the C programs of the termination corpora that CoAR's Athena route also translates to T2 (termcomp-t2,
# fse2022-t2, cav2018term-t2, fse2026-t2) into muCLP problems by the route's direct translation, which keeps calls as
# calls: per function a least-fixpoint predicate W_f (every execution of f from these arguments ends) and a
# greatest-fixpoint predicate T_f (f from these arguments cannot return this value), so the problem is valid exactly
# when the program terminates under the configuration's reading.  Every program of each corpus is translated, so a
# program has a muCLP form beside its T2 form where llvm2lts writes one, and a muCLP form alone where llvm2lts refuses a
# recursion other than a tail call (a T2 transition system has no call stack).
#
#   script/gen_direct_muclp.sh termcomp [OUT]     OUT default benchmarks/muCLP/termination/term-comp_direct (ignored);
#                                                 script/fetch_benchmarks.sh termcomp-direct-muclp runs this
#   script/gen_direct_muclp.sh fse2022 [OUT]      OUT default benchmarks/muCLP/termination/fse2022_direct (ignored), one
#                                                 set per reading (C, C_Mod, C_BV); script/fetch_benchmarks.sh
#                                                 fse2022-direct-muclp
#   script/gen_direct_muclp.sh cav2018term [OUT]  OUT default benchmarks/muCLP/termination/cav2018term_direct (ignored);
#                                                 script/fetch_benchmarks.sh cav2018term-direct-muclp
#   script/gen_direct_muclp.sh fse2026 [OUT]      OUT default benchmarks/muCLP/termination/fse2026_direct (ignored);
#                                                 script/fetch_benchmarks.sh fse2026-direct-muclp
#
# Needs what script/gen_termcomp_t2.sh needs (Docker, about 8 GB for the image, a full clone) and the corpus's programs
# (the submodule checked out; cav2018term is materialised first when absent, as script/gen_cav2018term_t2.sh does).
# Each program is run as main.exe -c <cfg> -p cterm <program>.c with the Printer as the route's solver
# (gen_termcomp_t2.sh's OUTPUT=muclp), and its printed problem is the output <name>.hes; solve one with
# main.exe -p muclp (it states termination: valid is YES, invalid is NO).  A program the direct route refuses is
# listed in the set's MANIFEST.tsv as refused, with the reason main.exe printed (a call of a function without a body,
# a construct the LLVM frontend does not read).
#
# THE PROGRAMS AND READINGS (the route's fields beside "route": ["Direct"] and the Printer):
#   termcomp     every C/ program of the TPDB submodule (as termcomp-t2), under termCOMP's C reading as for
#                termcomp-t2: "integers": ["Unbounded"], "regions": ["Unbounded_regions"] (integers without a range;
#                the direct route's LLVM frontend reads config/llvmfront/termcomp.json).  The T2 set's other fields
#                (hoisting, the accumulator form, simplifycfg) are llvm2lts's and not read here.
#   fse2022      every program of benchmark/loop and benchmark/recursion (as fse2022-t2), under the three readings
#                of script/gen_fse2022_t2.sh: C (Mathematical; a signed overflow ends the execution), C_Mod (Modulo,
#                signed_overflow Wraps) and C_BV (Bit_vector, signed_overflow Wraps; problems over bit-vector sorts,
#                which the muCLP reader of -p muclp reads).
#   cav2018term  every program of benchmarks/C/termination/cav2018term (as cav2018term-t2), under that set's reading:
#                integers without a range, and every value the program receives from outside (a __VERIFIER_nondet_T,
#                an uninitialised cell, a declared-only function's result) any integer whatever its C type,
#                "nondet_range": ["Unconstrained"], where termCOMP's rules give it its C type's range.  This set
#                serves the comparison with the ICSE 2022 termination paper (Xu, Chen, He) and MuVal of CAV 2021,
#                which read the llvm2kittel T2 files of these programs, where every such value is an unbounded
#                nondet(), so that its muCLP form reads the programs as its T2 form and the compared tools do.
#   fse2026      every program of benchmarks/C/termination/fse2026 (as fse2026-t2), termCOMP's C reading.
# LIST=FILE (source paths relative to the corpus's directory) translates only those programs; their outputs are then
# compared with the pin's lines for them only.  FIELDS_EXTRA (JSON members, e.g. '"floats": ["Floats_havoc"]') adds
# Athena fields to every reading, for a group of programs that translates only under an assumption or an
# over-approximation (as script/gen_assumed_t2.sh does for T2); such a run takes its own pins, PIN_PREFIX (default
# script/fetch/<mode>-direct-muclp; fse2022 appends .<set>), and SETS (fse2022, default "C C_Mod C_BV") limits the
# readings.
#
# THE PINS: script/fetch/{termcomp,cav2018term,fse2026}-direct-muclp.pinned and
# script/fetch/fse2022-direct-muclp.{C,C_Mod,C_BV}.pinned (tracked), as gen_termcomp_t2.sh writes and compares them;
# PIN_WRITE=DIR writes them into DIR instead.  Exit status: the first non-zero one of the runs (3: an output differs
# from its pin).
#
# Settings passed through: JOBS, TIMEOUT (default 300), DOCKER, DOCKER_MEMORY, KEEP_WORK, MIN_FREE_GB, IMAGE (an image
# already built; otherwise the first run builds one and the others reuse it).
set -u
export LC_ALL=C
what=${1:-}
PRINTER='"route": ["Direct"], "solver": ["Filename", "./config/solver/printer.json"]'
UNBOUNDED='"integers": ["Unbounded"], "regions": ["Unbounded_regions"]'
IMAGE=${IMAGE:-}
LIST=${LIST:-}
# GEN_CHECK_ONLY=1 (gen_termcomp_t2.sh's check mode, mode by mode and set by set) needs neither the submodules, the materialised programs nor an image.
EXTRA=${FIELDS_EXTRA:+, $FIELDS_EXTRA}
L=$(mktemp -d "${TMPDIR:-/tmp}/direct_muclp.XXXXXX") || exit 1
trap 'rm -rf "$L"' EXIT
rc_all=0
note() { [ "$1" -eq 0 ] || { echo "gen_direct_muclp: $2 ended with status $1" >&2; [ $rc_all -ne 0 ] || rc_all=$1; }; }
pin_write() { echo ${PIN_WRITE:+$PIN_WRITE/$(basename "$1")}; }

case $what in
  termcomp)
    OUT=${2:-benchmarks/muCLP/termination/term-comp_direct}
    SUB=benchmarks/upstream/term-comp
    [ -n "${GEN_CHECK_ONLY:-}" ] || [ -d "$SUB/C" ] || { echo "gen_direct_muclp: no $SUB/C (git submodule update --init $SUB)" >&2; exit 1; }
    pin=${PIN_PREFIX:-script/fetch/termcomp-direct-muclp}.pinned
    OUTPUT=muclp SUB=$SUB DIRS=C LIST=$LIST CFG_FIELDS="$PRINTER, $UNBOUNDED$EXTRA" PINNED=$pin IMAGE=$IMAGE \
      TITLE="termCOMP's C programs as muCLP problems by the direct route" \
      PIN_WRITE=$(pin_write "$pin") \
      script/gen_termcomp_t2.sh "$OUT"
    note $? termcomp ;;
  fse2022)
    OUT=${2:-benchmarks/muCLP/termination/fse2022_direct}
    SUB=benchmarks/upstream/fse2022-termination/benchmark
    [ -n "${GEN_CHECK_ONLY:-}" ] || [ -d "$SUB/loop" ] || { echo "gen_direct_muclp: no $SUB/loop (git submodule update --init benchmarks/upstream/fse2022-termination)" >&2; exit 1; }
    for set in ${SETS:-C C_Mod C_BV}; do
      case $set in
        C) fields='"integers": ["Mathematical"]' ;;
        C_Mod) fields='"integers": ["Modulo"], "signed_overflow": ["Wraps"]' ;;
        C_BV) fields='"integers": ["Bit_vector"], "signed_overflow": ["Wraps"]' ;;
      esac
      pin=${PIN_PREFIX:-script/fetch/fse2022-direct-muclp}.$set.pinned
      echo "== $set: $fields"
      OUTPUT=muclp SUB=$SUB DIRS="loop recursion" LIST=$LIST CFG_FIELDS="$PRINTER, $fields$EXTRA" PINNED=$pin IMAGE=$IMAGE \
        IMAGE_PREFIX=coar_athena_t2 \
        TITLE="FSE 2022 termination-bug C programs as muCLP problems by the direct route, set $set" \
        UPSTREAM=https://github.com/FSE2022benchmarks/-FSE-2022-Termination \
        PIN_WRITE=$(pin_write "$pin") \
        script/gen_termcomp_t2.sh "$OUT/$set"
      rc=$?; note $rc "set $set"
      [ $rc -eq 1 ] && exit 1
      [ -n "$IMAGE" ] || [ -n "${GEN_CHECK_ONLY:-}" ] || IMAGE="coar_athena_t2:$(git rev-parse --short=10 HEAD)"
    done ;;
  cav2018term)
    OUT=${2:-benchmarks/muCLP/termination/cav2018term_direct}
    SRC=benchmarks/C/termination/cav2018term
    if [ -z "${GEN_CHECK_ONLY:-}" ]; then
      if [ ! -d "$SRC" ]; then
        script/fetch_benchmarks.sh cav2018term || { echo "gen_direct_muclp: cannot materialise $SRC" >&2; exit 1; }
      fi
      script/fetch_benchmarks.sh --verify cav2018term ||
        { echo "gen_direct_muclp: $SRC differs from script/fetch/cav2018term.manifest" >&2; exit 1; }
    fi
    aeval=$(git ls-tree HEAD benchmarks/upstream/aeval 2>/dev/null | awk '{print $3}')
    if [ -z "$LIST" ] && [ -z "${GEN_CHECK_ONLY:-}" ]; then (cd "$SRC" && ls -- *.c) | sort > "$L/list"; LIST=$L/list; fi
    pin=${PIN_PREFIX:-script/fetch/cav2018term-direct-muclp}.pinned
    OUTPUT=muclp SUB=$SRC DIRS=. LIST=$LIST CFG_FIELDS="$PRINTER, $UNBOUNDED, \"nondet_range\": [\"Unconstrained\"]$EXTRA" \
      PINNED=$pin IMAGE=$IMAGE IMAGE_PREFIX=coar_athena_t2 \
      SOURCE_DESC="$SRC, materialised from the aeval submodule at ${aeval:-unknown} with script/fetch/cav2018term.patch" \
      TITLE="CAV 2018 (FreqTerm) termination C programs as muCLP problems by the direct route" \
      UPSTREAM=https://github.com/grigoryfedyukovich/aeval \
      PIN_WRITE=$(pin_write "$pin") \
      script/gen_termcomp_t2.sh "$OUT"
    note $? cav2018term ;;
  fse2026)
    OUT=${2:-benchmarks/muCLP/termination/fse2026_direct}
    SRC=benchmarks/C/termination/fse2026
    [ -n "${GEN_CHECK_ONLY:-}" ] || [ -d "$SRC" ] || { echo "gen_direct_muclp: no $SRC (run from the repository root)" >&2; exit 1; }
    if [ -z "$LIST" ] && [ -z "${GEN_CHECK_ONLY:-}" ]; then (cd "$SRC" && ls -- *.c) | sort > "$L/list"; LIST=$L/list; fi
    pin=${PIN_PREFIX:-script/fetch/fse2026-direct-muclp}.pinned
    OUTPUT=muclp SUB=$SRC DIRS=. LIST=$LIST CFG_FIELDS="$PRINTER, $UNBOUNDED$EXTRA" PINNED=$pin IMAGE=$IMAGE \
      IMAGE_PREFIX=coar_athena_t2 \
      SOURCE_DESC="$SRC, tracked in CoAR at tree $(git rev-parse --short=12 "HEAD:$SRC" 2>/dev/null || echo unknown)" \
      TITLE="FSE 2026 example C program as a muCLP problem by the direct route" \
      UPSTREAM="CoAR's own tree" \
      PIN_WRITE=$(pin_write "$pin") \
      script/gen_termcomp_t2.sh "$OUT"
    note $? fse2026 ;;
  *) echo "usage: script/gen_direct_muclp.sh termcomp|fse2022|cav2018term|fse2026 [OUT]" >&2; exit 2 ;;
esac
exit $rc_all
