#!/bin/bash
# Translate the few C programs of termCOMP's C category and of the FSE 2022 termination-bug set that CoAR's Athena
# route translates only under a configuration field that assumes something of the program (or over-approximates it),
# each under the fields its group names, into T2 transition systems of their own sets.  The generators' defaults stay
# as they are: these fields change other programs' outputs, or make a T2 file's meaning conditional, so they are
# applied only to the programs listed here.
#
#   script/gen_assumed_t2.sh termcomp [OUT]   OUT default benchmarks/LTS/termination/term-comp_llvm2lts_assumed
#                                             (ignored); script/fetch_benchmarks.sh termcomp-t2-assumed runs this
#   script/gen_assumed_t2.sh fse2022 [OUT]    OUT default benchmarks/LTS/termination/fse2022_llvm2lts_floats_havoc
#                                             (ignored); script/fetch_benchmarks.sh fse2022-t2-floats-havoc runs this
#
# Needs what script/gen_termcomp_t2.sh needs (Docker, about 8 GB for the image, a full clone) and the submodule of the
# corpus checked out.
#
# THE GROUPS (termcomp; each is gen_termcomp_t2.sh's default configuration, termCOMP's C reading, plus the fields):
#   external_no_effect  "external_calls": ["External_no_effect"], "floats": ["Floats_havoc"]
#       C/SV-COMP_Mixed_Categories/rekcba_{aso,nxt}_false-unreach-call.1.M1.c: they call void functions of the ECRobot
#       library that the program declares and does not define.  Read as returning and changing nothing the program
#       reads (a declared-only variable gets an arbitrary initial value); each function and variable so read is
#       listed in OUT/<group>/ASSUMPTIONS.tsv.  The programs also hold float values, read as arbitrary values: an
#       over-approximation, so a YES on such a file is an answer for the program and a NO is not.
#   assumed_safe  "memory": ["Assumed_safe"]
#       C/AProVE_memory_unsafe/svcomp_delete_alloca_unsafe.c: an ordered comparison of pointers into different
#       regions, undefined in C; under Assumed_safe an execution ends at its first memory-safety violation, so the
#       T2 file is about the executions that violate nothing.
#       C/AProVE_memory_unsafe/svcomp_delete_unsafe.c: the same reading (it compares an uninitialised pointer).
# THE GROUP (fse2022; gen_fse2022_t2.sh's three readings C, C_Mod, C_BV, each plus the field):
#   floats_havoc  "floats": ["Floats_havoc"]
#       loop/Missing_Corner-case_Handling_4_{NT,T}.c: a float records a maximum and is irrelevant to termination.
#       Read as arbitrary values: a YES (terminates) on such a file holds for the program, a NO does not (the
#       non-termination may need a float value the program cannot take); solve them as over-approximations.
#
# THE PINS: script/fetch/termcomp-t2.<group>.pinned and script/fetch/fse2022-t2-floats-havoc.<set>.pinned (tracked),
# as gen_termcomp_t2.sh writes and compares them; PIN_WRITE=DIR writes them into DIR instead.  Exit status: the first
# non-zero one of the runs (3: an output differs from its pin).
#
# Settings passed through: JOBS, TIMEOUT, DOCKER, DOCKER_MEMORY, KEEP_WORK, MIN_FREE_GB, IMAGE (an image already
# built; otherwise the first run builds one and the others reuse it).
set -u
export LC_ALL=C
what=${1:-}
DEFAULT_FIELDS='"integers": ["Unbounded"], "regions": ["Unbounded_regions"], "hoist": ["Hoisted"], "tail_recursion": ["Accumulated"], "control_flow": ["Simplified"], "wrap_form": ["Wrap_modulo"]'
IMAGE=${IMAGE:-}
# GEN_CHECK_ONLY=1 (gen_termcomp_t2.sh's check mode, group by group) needs neither the submodule nor an image.
L=$(mktemp -d "${TMPDIR:-/tmp}/assumed_t2.XXXXXX") || exit 1
trap 'rm -rf "$L"' EXIT
rc_all=0
note() { [ "$1" -eq 0 ] || { echo "gen_assumed_t2: $2 ended with status $1" >&2; [ $rc_all -ne 0 ] || rc_all=$1; }; }

case $what in
  termcomp)
    OUT=${2:-benchmarks/LTS/termination/term-comp_llvm2lts_assumed}
    SUB=benchmarks/upstream/term-comp
    [ -n "${GEN_CHECK_ONLY:-}" ] || [ -d "$SUB/C" ] || { echo "gen_assumed_t2: no $SUB/C (git submodule update --init $SUB)" >&2; exit 1; }
    for group in external_no_effect assumed_safe; do
      case $group in
        external_no_effect)
          extra='"external_calls": ["External_no_effect"], "floats": ["Floats_havoc"]'
          printf '%s\n' C/SV-COMP_Mixed_Categories/rekcba_aso_false-unreach-call.1.M1.c \
            C/SV-COMP_Mixed_Categories/rekcba_nxt_false-unreach-call.1.M1.c > "$L/$group" ;;
        assumed_safe)
          extra='"memory": ["Assumed_safe"]'
          printf '%s\n' C/AProVE_memory_unsafe/svcomp_delete_alloca_unsafe.c \
            C/AProVE_memory_unsafe/svcomp_delete_unsafe.c > "$L/$group" ;;
      esac
      pin=script/fetch/termcomp-t2.$group.pinned
      echo "== $group: $extra"
      SUB=$SUB DIRS=C LIST="$L/$group" CFG_FIELDS="$DEFAULT_FIELDS, $extra" PINNED=$pin IMAGE=$IMAGE \
        TITLE="termCOMP's C programs as T2 transition systems, group $group (only the programs it names)" \
        PIN_WRITE=${PIN_WRITE:+$PIN_WRITE/$(basename "$pin")} \
        script/gen_termcomp_t2.sh "$OUT/$group"
      rc=$?; note $rc "group $group"
      [ $rc -eq 1 ] && exit 1
      [ -n "$IMAGE" ] || [ -n "${GEN_CHECK_ONLY:-}" ] || IMAGE="coar_termcomp_t2:$(git rev-parse --short=10 HEAD)"
    done ;;
  fse2022)
    OUT=${2:-benchmarks/LTS/termination/fse2022_llvm2lts_floats_havoc}
    printf '%s\n' loop/Missing_Corner-case_Handling_4_NT.c loop/Missing_Corner-case_Handling_4_T.c > "$L/floats_havoc"
    LIST="$L/floats_havoc" FIELDS_EXTRA='"floats": ["Floats_havoc"]' PIN_PREFIX=script/fetch/fse2022-t2-floats-havoc \
      TITLE_EXTRA=", group floats_havoc (only the programs it names)" IMAGE=$IMAGE \
      PIN_WRITE=${PIN_WRITE:-} script/gen_fse2022_t2.sh "$OUT"
    note $? "group floats_havoc" ;;
  *) echo "usage: script/gen_assumed_t2.sh termcomp|fse2022 [OUT]" >&2; exit 2 ;;
esac
exit $rc_all
