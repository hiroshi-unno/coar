#!/bin/bash
# Translate the C programs of the FSE 2022 termination-bug benchmarks (Shi, Xie, Li, Zhang, Chen and Li, ESEC/FSE 2022,
# https://doi.org/10.1145/3540250.3549129; directory benchmark/ of the submodule benchmarks/upstream/fse2022-termination) into
# T2 transition systems with CoAR's Athena route, under three readings of C's integers, by running
# script/gen_termcomp_t2.sh once per reading in one Docker image.
#
#   script/gen_fse2022_t2.sh [OUT]    generate into OUT/C, OUT/C_Mod and OUT/C_BV (default
#                                     benchmarks/LTS/termination/fse2022_llvm2lts, which is ignored);
#                                     script/fetch_benchmarks.sh fse2022-t2 runs this
#
# Needs what script/gen_termcomp_t2.sh needs (Docker, about 8 GB for the image, a full clone) and the submodule
# benchmarks/upstream/fse2022-termination checked out.
#
# THE READINGS.  The authors' labels (_T terminates, _NT does not) are about the programs as they behave when built:
# the Signed_Overflow_Error_*_NT programs are bugs because a signed overflow wraps, and the authors' Ultimate runs
# used a 64-bit architecture.  So the two readings that keep the labels' meaning wrap signed arithmetic, LP64:
#   C_Mod  integers Modulo, signed_overflow Wraps: unbounded integer variables reduced modulo 2^width after each
#          operation, signed and unsigned alike (the rewriting's --wrap-integers=all, llvm2lts --mode int);
#   C_BV   integers Bit_vector, signed_overflow Wraps: bit-vectors of each type's width, signed overflow wrapping.
# The third is the control without any reduction, where a label may not hold:
#   C      integers Mathematical: mathematical integers bounded by their type's range; a signed overflow is
#          undefined behaviour and stops the execution (llvm2lts --signed-overflow=stops), as on the direct route.
# Each set is solved with the matching problem: -p ltsterm / ltsnterm, for C_BV under a configuration whose t2_integers is Bit_vector (muval_bv.json).
#
# THE PINS, script/fetch/fse2022-t2.<set>.pinned (tracked): one line per written T2 file, source_path <TAB> sha256 of
# the output, as script/gen_termcomp_t2.sh writes and compares them.  PIN_WRITE=DIR writes the three pins into DIR
# instead of comparing.  The exit status is the first non-zero one of the three runs (3: an output differs from its
# pin); every set is generated even when an earlier one differs.
#
# Settings passed through: JOBS, TIMEOUT, DOCKER, DOCKER_MEMORY, KEEP_WORK, LIST (source paths relative to
# benchmarks/upstream/fse2022-termination/benchmark), IMAGE (an image already built; otherwise the first run builds
# coar_athena_t2:<commit> and the other two reuse it).  SETS (default "C C_Mod C_BV") limits the readings run.
# FIELDS_EXTRA (configuration fields added to every reading's, e.g. '"floats": ["Floats_havoc"]'), PIN_PREFIX (default
# script/fetch/fse2022-t2: each set's pin is PIN_PREFIX.<set>.pinned) and TITLE_EXTRA (added to the manifests' title)
# serve script/gen_assumed_t2.sh, which writes the programs only such a field admits into a set of their own.
set -u
OUT=${1:-benchmarks/LTS/termination/fse2022_llvm2lts}
SETS=${SETS:-C C_Mod C_BV}
SUB=benchmarks/upstream/fse2022-termination/benchmark
[ -n "${GEN_CHECK_ONLY:-}" ] || [ -d "$SUB/loop" ] || { echo "gen_fse2022_t2: no $SUB/loop (git submodule update --init benchmarks/upstream/fse2022-termination)" >&2; exit 1; }
IMAGE=${IMAGE:-}
# GEN_CHECK_ONLY=1 (gen_termcomp_t2.sh's check mode, set by set) needs neither the submodule nor an image.
rc_all=0
# wrap_form: named so that the sets keep the form their pins were written in (see gen_termcomp_t2.sh).
for set in $SETS; do
  case $set in
    C) fields='"integers": ["Mathematical"], "wrap_form": ["Wrap_modulo"]' ;;
    C_Mod) fields='"integers": ["Modulo"], "signed_overflow": ["Wraps"], "wrap_form": ["Wrap_modulo"]' ;;
    C_BV) fields='"integers": ["Bit_vector"], "signed_overflow": ["Wraps"]' ;;
    *) echo "gen_fse2022_t2: unknown set $set" >&2; exit 2 ;;
  esac
  [ -z "${FIELDS_EXTRA:-}" ] || fields="$fields, $FIELDS_EXTRA"
  pin=${PIN_PREFIX:-script/fetch/fse2022-t2}.$set.pinned
  echo "== $set: $fields"
  SUB=$SUB DIRS="loop recursion" CFG_FIELDS="$fields" PINNED=$pin IMAGE=$IMAGE IMAGE_PREFIX=coar_athena_t2 \
    TITLE="FSE 2022 termination-bug C programs as T2 transition systems, set $set${TITLE_EXTRA:-}" \
    UPSTREAM=https://github.com/FSE2022benchmarks/-FSE-2022-Termination \
    PIN_WRITE=${PIN_WRITE:+$PIN_WRITE/$(basename "$pin")} \
    script/gen_termcomp_t2.sh "$OUT/$set"
  rc=$?
  [ $rc -eq 0 ] || { echo "gen_fse2022_t2: set $set ended with status $rc" >&2; [ $rc_all -ne 0 ] || rc_all=$rc; }
  [ $rc -eq 1 ] && exit 1   # a failure before or during the run, not a pin difference: the next set would fail alike
  [ -n "$IMAGE" ] || [ -n "${GEN_CHECK_ONLY:-}" ] || IMAGE="coar_athena_t2:$(git rev-parse --short=10 HEAD)"
done
exit $rc_all
