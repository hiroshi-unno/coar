#! /bin/bash
# Wrapper for invoking MuVal on an SV-COMP C task through the rewritten C pipeline: the new Ptr2Arr
# (lib/Ptr2ArrFC, on Frama-C), clang 19.1.7, CoAR's own LLVM frontend (lib/LLVMFront) or llvm2lts
# (lib/llvm2lts), then MuVal.
# It is the SV-COMP counterpart of script/termcomp/solver_llvm2lts.sh and takes the arguments of
# solver.sh beside it that this pipeline uses: --name, --version, --property=FILE (or --property FILE),
# --timeout=N (accepted, unused: the caller enforces the limit), --data-model=ILP32|LP64, --working-dir=DIR, --witness, --debug-mode, then the input file;
# and its own --integers=auto|c|math|bv, --frontend=llvm2lts|direct and --floats=havoc|exact|refuse.
#
# The answer is one line in SV-COMP's terms:
#   TRUE                  the property holds
#   FALSE(<property>)     it is violated: unreach-call, termination, no-overflow, valid-memsafety
#                         (some memory-safety check, which one not known), valid-memcleanup or
#                         no-data-race
#   UNKNOWN               no answer: a step refused the input, MuVal had none, or the property is
#                         not one this pipeline takes (the reason is on stderr)
#
# The property is read from the .prp file:
#   unreach-call      Ptr2Arr, llvm2lts --property unreach-call, -p ltssafe
#   termination       Ptr2Arr --assume-safety, llvm2lts --property termination, -p ltsterm.  An
#                     execution ends at its first memory-safety violation, which is sound under
#                     SV-COMP's convention that a task has no undefined behaviour: on such a task no
#                     execution is ended.  The same route answered 22 more termCOMP C tasks than the
#                     plain transformation with none wrong (C_assume against C, 2026-10-20).
#   no-overflow       Ptr2Arr --check-overflow (a signed operation that overflows at the data model's
#                     widths calls reach_error, the input's own being renamed), -p ltssafe
#   For unreach-call and no-overflow, Athena's allocation_counter Stopping_but_termination adds
#   Ptr2Arr --allocation-counter-stops: an allocation that no longer fits in a region's int indices
#   ends the execution instead of the counter starting again from 1, where a block after a
#   malloc(INT_MAX) shared the first block's index and reached reach_error in no C execution.
#   Termination keeps the cycle, which an execution allocating without bound needs.
#   valid-memsafety   Ptr2Arr --memory-safety --violation-markers=reach-error --memtrack-nonterminating:
#                     every check (valid-deref, valid-free, valid-memtrack) calls reach_error, the
#                     input's own being renamed, and one ltssafe run checks them all at once.  YES gives
#                     TRUE.  NO does not say which check failed, so the checks are then asked one at a
#                     time (valid-deref, valid-memtrack, valid-free; Ptr2Arr --violation-markers=split
#                     with that check's marker as the error), and the first NO gives FALSE(<check>).
#                     When none does, the answer is FALSE(valid-memsafety), which BenchExec scores as
#                     unknown, neither correct nor wrong.
#                     --memtrack-nonterminating: SV-COMP's valid-memtrack is a G property, so a block
#                     lost in an execution that never halts is a violation too, and a TRUE without
#                     that check would not be sound.  On the direct route a second run beside the
#                     first checks memtrack only where executions end and is believed only when it
#                     says NO, which then gives FALSE(valid-memtrack) (the Halting run, below).
#                     Both runs add --memtrack-narrow (Athena's memtrack_guess By_component): the
#                     set of lost blocks is guessed within one strongly connected component of the
#                     heap regions at a time and a heap region no root reaches is decided by its block
#                     table, which decides the same (proved) and was never slower on 141 tasks
#                     (memtrack FALSE 18 -> 19 answered, TRUE unchanged, 2026-11-11).
#   valid-memcleanup  Ptr2Arr --memory-cleanup --violation-markers=split --memtrack-nonterminating; the
#                     memcleanup marker is reach_error and the deref and free markers end the execution
#                     (a task with such a violation has undefined behaviour, after which nothing is
#                     required); -p ltssafe; on the direct route with the Halting run beside it, as above
#   no-data-race      Ptr2Arr --check-data-race: each instruction that accesses a location two threads
#                     may share becomes two atomic regions, the first checking the location's shadow
#                     against the other threads' pending accesses (a conflict calls reach_error, the
#                     input's own being renamed) and marking its own, the second unmarking it and
#                     running the instruction; -p ltssafe.  A program that creates no thread has no
#                     check and is TRUE.
#
# Why valid-memcleanup's marker is chosen in the IR.  llvm2lts has one error event, a call of reach_error (or
# __VERIFIER_error).  With --violation-markers=split Ptr2Arr writes each violation as a call of its own
# function, __p2a_violation_<property>, defined as _Exit(<status>), and leaves the input's reach_error an
# ordinary function of the program.  So the wrapper renames, in clang's textual IR, the input's
# reach_error and __VERIFIER_error to __p2a_input_reach_error and __p2a_input___VERIFIER_error, which
# llvm2lts reads as the end of the execution (they are not the property at hand), and the memcleanup
# marker to reach_error, so that a deref or free violation (undefined behaviour, after which nothing
# is required) ends the execution instead of being reported as a leak.  A defined reach_error is still the error event: llvm2lts does not follow
# the body of a function it models.  The other markers stay defined as _Exit, which ends the execution.
#
# Integers (--integers), by default auto, and c for no-overflow:
#   auto              chosen per program by Ptr2Arr (--integers=auto): bit-vectors where a bitwise
#                     operation needs them, else mathematical integers with a reduction modulo 2^N placed
#                     wherever Frama-C's value analysis (Eva) cannot show that a value stays in its
#                     type's range; Eva past its time budget is skipped, every reduction then placed.
#                     The environment's P2A_AUTO_TIMEOUT (seconds) and P2A_EVA_PRECISION (0 to 11) set
#                     the Athena configuration's eva_timeout_s and eva_precision, whose defaults are
#                     15 s and level 1.
#                     It is not the default for no-overflow, whose check is of the signed operations at
#                     the data model's widths and is read in c's terms.
#   c                 llvm2lts --mode int-wrap-unsigned: C's reading, which SV-COMP's verdicts follow.
#                     Every value is kept as its unsigned representative in [0, 2^N) and every result is
#                     reduced into that range (the IR's arithmetic), so unsigned arithmetic and the
#                     narrowing and sign-changing conversions wrap; a signed operation the IR marks nsw
#                     is a promise, and an execution where it overflows (undefined in C) stops there; a
#                     __VERIFIER_nondet_T is one of T's values; and the bit operations with a constant
#                     operand (masks, shifts by a constant, ~) are read.  The wrap-around is made in
#                     llvm2lts from the IR, where clang has made the conversions and written the
#                     signedness on each instruction, not in Ptr2Arr.
#   math              llvm2lts --mode int: mathematical integers, no wrap-around and no bit
#                     operations; a task whose verdict rests on an unsigned wrap-around may be answered
#                     wrongly.
#   bv                llvm2lts --mode bv, -p ltsterm / ltssafe with t2_integers Bit_vector: every value a bit-vector of its width.
# With c, a task the Int reading cannot take because of a bit operation it does not translate (an
# and/or/xor of two variables, a shift by a variable amount: llvm2lts answers UNKNOWN with that reason)
# is converted again with bv, from Ptr2Arr on (whose regions differ between the two, see below), and
# MuVal is given the bit-vector problem.  The bit-vector reading is C's: the values are the IR's
# two's-complement ones, so the verdict follows the same semantics.
# Every Ptr2Arr run of an Int mode is given --unbounded-regions: llvm2lts reads an array as having no
# length, so no allocation can exhaust a region, and a nondeterministic-length allocation does not reach
# the exhaustion check.  Not with bv, where an index is a bit-vector that wraps.  Every Ptr2Arr run is
# given --scalar-cells, and llvm2lts --hoist=yes, as in the termCOMP wrapper.
# Every Ptr2Arr run is given --allocation-may-fail: sv-benchmarks' conventions (c/CONVENTIONS.md, since
# after SV-COMP 2026) say malloc, calloc and realloc may return NULL, and its memsafety-sanity tasks
# expect a failed allocation to reach an assertion that tests for it; alloca never fails there.
# Every Ptr2Arr run of unreach-call, no-overflow and termination is given --skip-printed-strings
# (Athena's print_strings Skip_outside_safety): printf's %s of a program string prints nothing rather
# than reading the string in a loop, which those properties never look at and a verifier must go round
# once per character (every Juliet task prints through printLine); the memory-safety, memcleanup and
# no-data-race runs still read it.
#
# Frontend (--frontend):
#   direct (default)    the IR is read by CoAR itself (lib/LLVMFront, -p llvmsafe/llvmterm, with bv the
#                       frontend configuration's "integers" Bit_vector); every step before it is llvm2lts's.  The reading goes to
#                       CoAR as the Athena configuration's llvmfront, a file written in the work
#                       directory: c is Wrap_unsigned
#                       (llvm2lts's int-wrap-unsigned), math and auto the mathematical reading, with the task's
#                       data model; the direct translation refuses with UNKNOWN on stderr, which MuVal's
#                       answer MAYBE carries, so the bv reconversion reads that reason.
#   llvm2lts            the IR is translated to T2 by llvm2lts and MuVal reads it (-p lts*).
#
# Floating point (--floats, direct frontend only), by default exact:
#   havoc             LLVMFront's float_reading Havoc: every floating-point result (operation, constant,
#                     intrinsic, __VERIFIER_nondet_float/double) is an arbitrary value of its width, a
#                     comparison an arbitrary truth value and a conversion to an integer an arbitrary
#                     value in range.  The problem over-approximates the program, so its YES is TRUE; a
#                     NO is kept only when no arbitrary value can reach an integer or a branch, and
#                     otherwise becomes MAYBE (UNKNOWN), with the reason on stderr.  Floating-point
#                     objects reach LLVMFront when Ptr2Arr keeps them in typed regions; one in a byte
#                     region is refused there.  The bv reconversion of c uses LLVMFront's defaults, so
#                     floating point is refused on it.
#   exact             LLVMFront's float_reading Exact: a float or double is a term of the IEEE
#                     floating-point sort of its format and every operation, comparison and conversion is
#                     IEEE 754's (round to nearest even), so a NO stands, except where the program reads
#                     a float's bit pattern (a NaN's pattern is not kept), which makes it MAYBE as under
#                     havoc.  The default: on fifteen float tasks it decides eleven where havoc decides
#                     none.  Its bit-precise problems may cost MuVal more than havoc's on tasks havoc
#                     answers TRUE, which --floats=havoc recovers.
#   refuse            floating point is refused (UNKNOWN), as before 2026-11-03.
#
# All of it is one run of CoAR under an Athena configuration this script writes (the frontend as the
# route, the reading of the integers, the options above, the MuVal configuration, clang, Frama-C's share
# directory): CoAR runs Ptr2Arr and llvm2lts (both linked in), clang and MuVal itself, with -p csafe,
# cterm, cnooverflow, cmemsafe, cmemcleanup or cnodatarace by the property, and makes the marker choice and the
# bit-vector conversion described above.
#
# Witnesses (--witness): witness.yml in the caller's directory, format 2.1, written by athena-witness from
# the new Ptr2Arr's record.  On the direct frontend the Athena configuration also sets witness and MuVal
# runs under the property's witness configuration (config/solver/svcomp/muval_athena_<property>_witness.json), so CoAR
# prints after its verdict what the deciding side's checked certificate says over the C variables at the
# loop heads, and athena-witness reads it: after TRUE the loop invariants (unreach-call, no-overflow) and
# loop transition invariants (termination), after FALSE the first visit of each loop on the violating
# path as an assumption and the reached function narrowing the target.  Without such lines (a verdict
# without a certificate, the llvm2lts frontend, the bit-vector reading) the witness has neither.  For
# a program that creates threads CoAR also prints a line per thread and, after FALSE, the moves of the
# violating interleaving, and athena-witness writes the violation witness in format 2.2 with a
# thread_id on each waypoint (the format version passed here, 2.1, is for the rest); for no-data-race
# its last segment holds the two conflicting accesses.
#
# The tools are where the SV-COMP archive puts them (script/svcomp/Dockerfile), under the directory
# above this script; each can be overridden: COAR_EXE (built with Frama-C 33 and llvm2lts), CONFIG_DIR,
# WORKING_DIR, FRAMAC_SITE_SHARE, CLANG19, ATHENA_WITNESS.  MUVAL_CONFIG overrides the MuVal configuration of every property, LLVMFRONT_FIELDS adds LLVMFront fields.  Intermediate
# files go to a fresh directory under $TMPDIR, removed at the end unless KEEP_WORK=1.

set -euo pipefail
# An array that may be empty is expanded as ${a[@]+"${a[@]}"}: before bash 4.4, "${a[@]}" of an empty array
# is an unbound variable under set -u, which ended the script (and turned a decided answer into UNKNOWN).

COAR_ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
CALLED_CWD=$(/usr/bin/realpath "$(pwd)")
CONFIG_DIR="${CONFIG_DIR:-${COAR_ROOT_DIR}/config}"
# Where CoAR runs: its configurations name nested ones by relative path.
WORKING_DIR="${WORKING_DIR:-${COAR_ROOT_DIR}}"
COAR_EXE="${COAR_EXE:-${COAR_ROOT_DIR}/bin/coar}"
FRAMAC_SITE_SHARE="${FRAMAC_SITE_SHARE:-${COAR_ROOT_DIR}/share/frama-c}"
CLANG19="${CLANG19:-${COAR_ROOT_DIR}/bin/llvm-19.1.7/bin/clang-19}"
# The witness writer (lib/athenaWitness)
ATHENA_WITNESS="${ATHENA_WITNESS:-${COAR_ROOT_DIR}/bin/athena-witness}"
COAR_LD_LIBRARY_PATH="${COAR_ROOT_DIR}/lib/dg:${COAR_ROOT_DIR}/lib/apron:${COAR_ROOT_DIR}/lib/deps"
# MuVal's configuration is chosen per property once the property is known (below), unless MUVAL_CONFIG
# is given, which then serves every property.
MUVAL_CONFIG_GIVEN="${MUVAL_CONFIG:-}"

DEBUG_MODE=false
debug_log() { if $DEBUG_MODE; then echo "[DEBUG] $*" >&2; fi; }

# The processor seconds this run has used so far, as BenchExec counts them (every process of the run) where
# this script can see that: the cgroup holding it, read as MuVal's certificate deadline reads it
# (ForkGuard.run_cpu_used_s): cgroup v2's usage_usec in cpu.stat of a directory with a cgroup.type (the
# hierarchy's root has none, and its count is the machine's), else v1's cpuacct.usage when the path is not "/";
# believed only when at this script's start it was below CPU_DEADLINE_S, since a cgroup that had used the whole
# limit before the run began is not the run's.  The larger of that and this shell's own and waited-for
# children's time (bash's times).  Whole seconds, rounded down.
CPU_DEADLINE_S=${CPU_DEADLINE_S:-780}
cgroup_cpu_s() {
    local rel dir line n
    rel=$(sed -n 's/^0:://p' /proc/self/cgroup 2>/dev/null | head -n 1)
    if [[ -n $rel ]]; then
        dir=/sys/fs/cgroup${rel%/}
        if [[ -e $dir/cgroup.type ]]; then
            n=$(sed -n 's/^usage_usec \([0-9]*\)$/\1/p' "$dir/cpu.stat" 2>/dev/null | head -n 1)
            [[ -n $n ]] && { echo $(( n / 1000000 )); return 0; }
        fi
    fi
    line=$(grep -E '^[0-9]+:([^:]*,)?cpuacct(,[^:]*)?:' /proc/self/cgroup 2>/dev/null | head -n 1)
    rel=${line#*:*:}
    [[ -n $line && $rel != / ]] || return 0
    for dir in /sys/fs/cgroup/cpuacct /sys/fs/cgroup/cpu,cpuacct /sys/fs/cgroup/cpuacct,cpu; do
        n=$(cat "$dir$rel/cpuacct.usage" 2>/dev/null) || continue
        [[ $n =~ ^[0-9]+$ ]] && { echo $(( n / 1000000000 )); return 0; }
    done
    return 0
}
cpu_at_start=$(cgroup_cpu_s)
run_cpu_used_s() {
    local own cg
    own=$(times | awk '{ for (i = 1; i <= NF; i++) { split($i, a, "m"); sub("s", "", a[2]); t += a[1] * 60 + a[2] } }
                       END { printf "%d\n", t }')
    cg=""
    [[ -n $cpu_at_start && $cpu_at_start -lt $CPU_DEADLINE_S ]] && cg=$(cgroup_cpu_s)
    if [[ -n $cg && $cg -gt $own ]]; then echo "$cg"; else echo "$own"; fi
}

# The processor seconds the processes of the session $1 (a run start_coar began) have used so far, whole
# seconds: ps's cumulative time of each process still running, summed.
session_cpu_s() {
    ps -s "$1" -o cputimes= 2>/dev/null | awk '{ t += $1 } END { printf "%d\n", t }'
}

# Runs CoAR on the Athena configuration $1 after the verdict, for a witness only, with its output in $2
# (start_coar), and stops it after $3 seconds of wall time or as soon as the run would pass its
# processor-time deadline, read every second: the run's cgroup count where this script can read it (under
# BenchExec; it includes every process, those already ended too), else the processor time used before the
# rerun (run_cpu_used_s) plus what the rerun's processes still running have used, which misses those that
# ended (the rewriting's Frama-C and clang, about 11 s on random1d) -- reaching CPU_DEADLINE_S less
# RERUN_MARGIN_S (default 10), or this script's wall time reaching CPU_DEADLINE_S.  A run that BenchExec stops at its limit scores UNKNOWN whatever it printed, and the
# verdict is already decided, so a rerun must never risk it.  The deadline is checked against what the
# rerun actually uses, not against a guess of how many processors it may use: on random1d a rerun used
# about 1.3 processors on a 16-processor machine, and a guess of "every processor" stopped every rerun on
# a large machine before it began.  Fails without starting when less than the margin is left.
bounded_rerun() {
    local cfg=$1 raw=$2 cap=$3 base pid n=0 used cg margin=${RERUN_MARGIN_S:-10}
    base=$(run_cpu_used_s)
    if (( base + margin >= CPU_DEADLINE_S || SECONDS + margin >= CPU_DEADLINE_S )); then
        debug_log "rerun not started: ${base} s of processor time and ${SECONDS} s of wall time used, deadline ${CPU_DEADLINE_S} s"
        return 1
    fi
    start_coar "$cfg" "$raw" 2> /dev/null
    pid=$coar_pid
    while [[ ! -e $raw.done && $n -lt $(( cap * 10 )) ]]; do
        sleep 0.1; n=$((n + 1))
        if (( n % 10 == 0 )); then
            used=$(( base + $(session_cpu_s "$pid") ))
            if [[ -n $cpu_at_start && $cpu_at_start -lt $CPU_DEADLINE_S ]]; then
                cg=$(cgroup_cpu_s)
                [[ -n $cg && $cg -gt $used ]] && used=$cg
            fi
            if (( used + margin >= CPU_DEADLINE_S || SECONDS + margin >= CPU_DEADLINE_S )); then
                debug_log "rerun stopped at the deadline: ${used} s of processor time, ${SECONDS} s of wall time"
                break
            fi
        fi
    done
    [[ -e $raw.done ]] || kill -KILL -- "-$pid" 2>/dev/null || true
    wait "$pid" 2> /dev/null || true
    return 0
}

run_with_coar_lib() { env LD_LIBRARY_PATH="$COAR_LD_LIBRARY_PATH${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" "$@"; }

timeout=""
property_file=""
witness_output=false
data_model="LP64"
integers=""
frontend="direct"
floats="exact"
inputs=()
while (( $# > 0 )); do
    case $1 in
    --name ) echo "MuVal"; exit 0 ;;
    --version ) run_with_coar_lib "$COAR_EXE" --version; exit 0 ;;
    --timeout=* ) timeout="${1#--timeout=}"; shift ;;
    --property ) property_file="$2"; shift 2 ;;
    --property=* ) property_file="${1#--property=}"; shift ;;
    --data-model=* ) data_model="${1#--data-model=}"; shift ;;
    --integers=* ) integers="${1#--integers=}"; shift ;;
    --frontend=* ) frontend="${1#--frontend=}"; shift ;;
    --floats=* ) floats="${1#--floats=}"; shift ;;
    --working-dir=* ) shift ;;  # accepted for solver.sh's callers; the work is under $TMPDIR
    --witness ) witness_output=true; shift ;;
    --debug-mode ) DEBUG_MODE=true; shift ;;
    --* ) echo "error: unrecognized option: $1" >&2; exit 2 ;;
    * ) inputs+=("$1"); shift ;;
    esac
done

case $data_model in
    ILP32 | LP64 ) ;;
    * ) echo "error: unknown data model: $data_model (expected ILP32 or LP64)" >&2; exit 2 ;;
esac
case $integers in
    "" | auto | c | math | bv ) ;;
    * ) echo "error: unknown --integers: $integers (expected auto, c, math or bv)" >&2; exit 2 ;;
esac
case $frontend in
    llvm2lts | direct ) ;;
    * ) echo "error: unknown --frontend: $frontend (expected llvm2lts or direct)" >&2; exit 2 ;;
esac
case $floats in
    havoc ) float_reading=Havoc ;;
    exact ) float_reading=Exact ;;
    refuse ) float_reading=Refuse ;;
    * ) echo "error: unknown --floats: $floats (expected havoc, exact or refuse)" >&2; exit 2 ;;
esac

src=""
for a in ${inputs[@]+"${inputs[@]}"}; do
    case "$a" in *.c|*.i) src="$a" ;; esac
done
if [[ -z "$src" ]]; then echo "error: no .c or .i input found" >&2; exit 2; fi
if [[ ! -f "$src" ]]; then echo "error: input file not found: $src" >&2; exit 2; fi
# The input as given, which a witness names; it is read from the caller's directory
src_given="$src"
src=$(/usr/bin/realpath -- "$src")
if [[ -z "$property_file" || ! -f "$property_file" ]]; then
    echo "error: a property file is required (--property=FILE)" >&2
    exit 2
fi
property_file=$(/usr/bin/realpath -- "$property_file")

# The property, from the .prp file's text with white space removed (its name is not relied on),
# matched whole: coverage-error-call.prp also names reach_error, under COVER.
prp=$(tr -d ' \t\r\n' < "$property_file")
check() { printf 'CHECK(init(main()),LTL(%s))' "$1"; }
case "$prp" in
    "$(check 'G!call(reach_error())')" | "$(check 'G!call(__VERIFIER_error())')" ) property=unreach-call ;;
    "$(check 'Fend')" ) property=termination ;;
    "$(check 'G!overflow')" ) property=no-overflow ;;
    "$(check 'Gvalid-memcleanup')" ) property=valid-memcleanup ;;
    "$(check 'G!data-race')" ) property=no-data-race ;;
    * )
        property=""
        # valid-memsafety: the three CHECKs, in any order, and nothing else
        rest="$prp"
        for sub in valid-free valid-deref valid-memtrack; do
            rest="${rest/"$(check "G$sub")"/}"
        done
        if [[ -z "$rest" && "$prp" == *valid-free* && "$prp" == *valid-deref* && "$prp" == *valid-memtrack* ]]; then
            property=valid-memsafety
        fi
        ;;
esac

work=$(mktemp -d "${TMPDIR:-/tmp}/svcomp_llvm2lts.XXXXXX")
# CoAR runs in sessions of their own (start_coar), stopped here with everything they started when the
# script ends before them
coar_sessions=()
cleanup() {
    local pid
    for pid in ${coar_sessions[@]+"${coar_sessions[@]}"}; do kill -KILL -- "-$pid" 2>/dev/null || true; done
    [[ "${KEEP_WORK:-0}" == 1 ]] || rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 130' INT TERM

answer_unknown() { echo "reason: $*" >&2; echo "UNKNOWN"; exit 0; }

# The lines CoAR printed after its verdict: on the direct route with a witness asked for, what the
# deciding side's certificate says about the loop heads of the new Ptr2Arr's output (after a YES the
# loop invariants and transition invariants, after a NO the loop-head visits of the violating path and
# the function it ends in).  Empty when there are none, which gives a witness without them.
witness_lines="$work/witness.lines"
: > "$witness_lines"

# Writes the witness for an answer, when asked for, to witness.yml in the caller's directory (format
# 2.1, both results), by athena-witness from the new Ptr2Arr's record, which maps every location of its
# output back to the input, with the lines above when there are any; the record is the bit-vector
# conversion's when there was one, since that is the run that answered.  A result athena-witness gives
# no witness (exit status 2: a violated termination without a cycle, a violated memtrack or memcleanup, a
# TRUE of memory safety, memcleanup or no-data-race) gets none, and its reason goes to stderr.  Returns 1
# when no witness was written for a result that needs one, so that finish answers UNKNOWN instead: with
# --witness every answer comes with a witness, except the results the SV-COMP 2027 rules score without
# one, where their table of witness formats says "not supported" (no witness required) or "demo": a TRUE
# of valid-memsafety (a format 2.4 demo), of valid-memcleanup and of no-data-race (not supported), and a
# violation of valid-memtrack or valid-memcleanup (a format 2.3 demo).  A no-data-race violation is not
# among them: it needs a format 2.2 witness.  Without the no-data-race TRUE here, every correct TRUE of
# that property was answered UNKNOWN (188 of them in one full run of the C tasks), and likewise every
# memcleanup violation (11).
witness_optional() {
    case "$1" in
        TRUE ) [[ $property == valid-memsafety || $property == valid-memcleanup || $property == no-data-race ]] ;;
        "FALSE(valid-memtrack)" | "FALSE(valid-memcleanup)" ) true ;;
        * ) false ;;
    esac
}
write_witness() {
    $witness_output || return 0
    local result record stem invariant_opts=() violated_opts=()
    case "$1" in
        TRUE ) result=true ;;
        FALSE* ) result=false ;;
        * ) return 0 ;;
    esac
    case "$1" in
        "FALSE(valid-deref)" | "FALSE(valid-free)" | "FALSE(valid-memtrack)" )
            violated_opts=(--violated "${1:6:${#1}-7}") ;;
    esac
    stem=$(basename -- "$src"); stem="${stem%.c}"; stem="${stem%.i}"
    record="$steps_dir/${stem}_bv_Ptr2ArrFC.p2a.json"
    [[ -f $record ]] || record="$steps_dir/${stem}_Ptr2ArrFC.p2a.json"
    if [[ ! -f $record ]]; then
        echo "error: no Ptr2Arr record; no witness written" >&2
        witness_optional "$1"; return
    fi
    [[ -s $witness_lines ]] && invariant_opts=(--invariants "$witness_lines")
    compose_witness() {
        ( cd "$CALLED_CWD"
          [ -e witness.yml ] && chmod a+rw witness.yml
          run_with_coar_lib "$ATHENA_WITNESS" --input "$src_given" --record "$record" --property "$property_file" \
              --result "$result" --data-model "$data_model" ${invariant_opts[@]+"${invariant_opts[@]}"} ${violated_opts[@]+"${violated_opts[@]}"} \
              "$@" --producer-version "$(run_with_coar_lib "$COAR_EXE" --version)" -o witness.yml ) 2> "$work/witness.err"
        local status=$?
        cat "$work/witness.err" >&2
        return $status
    }
    compose_witness || { echo "athena-witness: exit status $?; no witness written" >&2; witness_optional "$1"; return; }
    local line
    if [[ $property == no-overflow && $result == false ]] && line=$(overflow_target_line); then
        compose_witness --target-line "$line" \
            || { echo "athena-witness: exit status $? with --target-line $line; no witness written" >&2; witness_optional "$1"; return; }
    fi
}

# A no-overflow violation is often found without a path (the dual's refutation), and then athena-witness
# can only guess which of several operations is the target: it takes the first and names the candidates'
# lines ("guessed the target: ... on lines 23, 25, 27, ...").  A witness at an operation that cannot
# overflow is refuted, which scores as no witness.  So CoAR is run again once per candidate line with
# only that line's operations checked (Athena's overflow_lines; an overflow on another line ends the
# execution): a NO says an overflow on that line is reachable with none before it, so that line is the
# target; a YES rules the line out, and when every line but one is ruled out the last one is the target,
# since the first run's NO says some line's is reachable.  Prints the line, or fails when no run decided.
# Each rerun has OVERFLOW_RERUN_S seconds of wall time (default 120; the line that decided random1d took 16 to
# 24 s here and more than 30 s on an 8-processor EC2 machine) and is bounded by the deadline (bounded_rerun);
# the answer is the first run's either way.  On ESOP2008-random1d the guess
# was line 23 (a + 1, which cannot overflow, since a < x <= max) and the overflow is x + 1 on line 27.
overflow_target_line() {
    local lines l raw verdict left=() undecided
    lines=$(sed -n 's/^athena-witness: guessed the target: [0-9]* candidates for no-overflow on lines \([0-9, ]*\), took the first.*/\1/p' \
        "$work/witness.err" | head -n 1 | tr -d ' ' | tr ',' ' ')
    [[ -n $lines ]] || return 1
    undecided=($lines)
    for l in $lines; do
        if (( ${#undecided[@]} == 1 )); then
            debug_log "overflow target: every other candidate line ruled out, line ${undecided[0]}"
            echo "${undecided[0]}"; return 0
        fi
        raw="$work/answer_line$l.raw"
        sed -e "s/}]\$/, \"overflow_lines\": [$l]}]/" \
            -e "s#\"work_dir\": \"$work/steps\"#\"work_dir\": \"$work/steps_line$l\"#" "$work/athena.json" > "$work/athena_line$l.json"
        bounded_rerun "$work/athena_line$l.json" "$raw" "${OVERFLOW_RERUN_S:-120}" || return 1
        verdict=$(tr -d '\r' < "$raw" 2> /dev/null | grep -m 1 -x -E 'YES|NO|MAYBE' || true)
        debug_log "overflow target: line $l alone: ${verdict:-no answer}"
        case $verdict in
            NO ) echo "$l"; return 0 ;;
            YES ) left=()
                  for u in "${undecided[@]}"; do [[ $u == "$l" ]] || left+=("$u"); done
                  undecided=("${left[@]}") ;;
        esac
    done
    (( ${#undecided[@]} == 1 )) && { echo "${undecided[0]}"; return 0; }
    return 1
}

finish() { write_witness "$1" || answer_unknown "$1 without the witness --witness asks for"; echo "$1"; exit 0; }

# The directory of the run that answered, whose Ptr2Arr record the witness reads (see the Halting run below)
steps_dir="$work/steps"

case $property in
    unreach-call ) problem=csafe ;;
    termination ) problem=cterm ;;
    no-overflow ) problem=cnooverflow ;;
    valid-memsafety ) problem=cmemsafe ;;
    valid-memcleanup ) problem=cmemcleanup ;;
    no-data-race ) problem=cnodatarace ;;
    * ) answer_unknown "the property of $property_file is not one this pipeline takes" ;;
esac
if [[ -z $integers ]]; then
    case $property in no-overflow ) integers=c ;; * ) integers=auto ;; esac
fi
# MuVal's configuration, one file per property under config/solver/svcomp/ (muval_athena_<property>.json, the
# property's dashes written as underscores), so that a setting tuned for one property reaches no other;
# with a witness on the direct route, its _witness copy (below), which also returns the deciding side's
# checked certificate.  Every file starts as a copy of muval_yesno.json (the _witness ones of
# muval_yesno_witness.json), the configuration every property ran under before the split.  Termination's and
# unreach-call's _witness files also give the certificate at most 60 s (certificate_budget_s): MuVal writes the verdict
# after the certificate, and a certificate check that ran on for minutes after a verdict decided in seconds otherwise
# left the run with no verdict when the time limit stopped it; past the budget the verdict comes without a certificate.
# Termination's two files solve with the PCSat chain _mod2 (config/solver/pcsat_muval_mod2.json and
# pcsat_fixpoint_witness_mod2.json): the shipped chain with the array template's parity qualifiers (add_mod2_quals),
# without which a non-termination proof that needs "x stays even, n is odd" cannot be written, so programs that diverge
# only for odd inputs (termination-input-range) were never answered.  They also cap MuVal's pass-through inlining
# (optimizer passthrough_size_cap 100, config/muclp/optimizer/enable_passthrough_cap_100.json): copying each join
# predicate into every predecessor grows a chain of branches exponentially, and on state machines (locks_test_locks_8
# and _9) the dual's preprocessing then spent its whole budget on the CNF of the copies; capped, both are answered in
# 9 of 10 runs against 0 of 10.  Unreach-call keeps the uncapped inlining, which a float loop needed (5 of 5 runs
# against 0 of 5 capped).
# Termination's chain also offers, as a qualifier, the cell a clause writes into an array it passes on (the qualifier
# generator's families.store_readbacks; the chain's files end in _mod2_readback): the length a block was allocated with
# reaches the clauses only as a term, so the loop that releases a function's alloca and variable-length blocks by their
# lengths could not be shown to advance, and a program with one variable-length array got no answer.
# The chain's validator and resolver also ask a question again when its model gives 0 to a value a clause stores into
# an array, with that value nonzero (examples.diversify.stored_values, the resolver's diversify_stored_values): a
# nondeterministic value kept on one side of a test was 0 in every example, so a loop whose index a 0 cell sends forward
# and the next, negative, cell sends back (termination-15 array14, array15) had no example to refute it from.
# Unreach-call's two files solve with the PCSat chain _steps (config/solver/svcomp/pcsat_muval_fp_steps.json and
# pcsat_fixpoint_witness_fp_steps.json), the shipped chain with four qualifier families: the residues x mod c of a
# counter that a clause steps by a constant c from 2 to 8 (offset_modulus), the same residues at the positions the
# clauses relate to such a counter (stride_related), an atom about the memory after a call also about the memory before
# it (arg_transpositions Paired_transpositions), and store_readbacks.  Without them a loop that counts by two and is
# left on an equality, a property about a residue, and a recursive function that updates a variable through a pointer
# have no invariant in the hypothesis space.
# Every file's PCSat chains (both sides) ask a satisfiability question with a free floating-point variable in a Z3
# context of its own, through a tactic solver (PCSat's z3.fp_fresh_context; config/solver/svcomp/pcsat_muval_fp.json
# and pcsat_fixpoint_witness_fp.json, copies of the shared pcsat_muval.json and pcsat_fixpoint_witness.json with that
# field, their _steps copies, and the _mod2 files): a pooled, pushed context makes Z3 answer with its incremental core instead of
# bit-blasting, and a float polynomial question answered in 0.35 s by a fresh context took 58 s after one push.
# The tactic is "qffp" for 5 s, then "default" for 20 s, then "qffp", since the two tactics decide different float
# questions in time.  Questions without a free float variable are asked as before.  On 284 float tasks at 90 s with
# --witness this answered 132 against 126 for "default" then "qffp", with no wrong answers.
# Every file lets MuVal's ground solve expand a quantifier over Booleans into at most 16 valuations
# (ground_query_solve finite_binder_combos), an equivalence, so its answers stay exact: LLVMFront's Ite writes a
# nondeterministic Boolean choice as such a quantifier, which the ground solve otherwise declined.  The _witness
# files also look for a violation path when the dual decided the NO (violation_sources Refutation_ground_and_dual),
# and give every certificate at most 60 s (certificate_budget_s), since that search runs after the verdict and before
# the verdict line is written; valid-memsafety's names the error event reached when there is no path (error_reached).
# Every _witness file also cuts that budget to what is left of 780 s of processor time (certificate_cpu_deadline_s),
# so that a verdict decided near the competition's 900 s processor-time limit is not lost to its own certificate
# (past it, a termination NO with one cut point still gets its cycle-head witness and anything else comes without
# a certificate).  The count is the run's cgroup's where the process can read it (BenchExec's own count: this
# script, the Halting run beside the first, every child), else the CoAR process's own time, all its domains, plus
# the children it waited for (clang, Ptr2Arr, Eva).  Once MuVal's race is decided its losing side stops computing,
# so the certificate's processor time is about its wall time.
# The two routes are tuned under different rules.  Without --witness anything may be changed for more
# answers (the MuVal file, the PCSat chain, LLVMFront's, Ptr2Arr's and Athena's fields), even where the
# witness lines are lost.  With --witness, which the competition's tool-info module always passes, the
# configuration must still produce a witness: the _witness file keeps print_certificates and
# violation_sources (and its primal PCSat recording witness.unsat), the Athena configuration keeps witness
# and work_dir, LLVMFront keeps every loop head as a cut point and inlines none of the program's own
# functions; a change there is checked by the witnesses being written and confirmed by a validator, not by
# the answers alone.  LLVMFront's fields below (small_problem) are shared by both routes, so a change meant
# for one route first separates them.
muval_config_stem="${CONFIG_DIR}/solver/svcomp/muval_athena_${property//-/_}"
MUVAL_CONFIG="${MUVAL_CONFIG_GIVEN:-${muval_config_stem}.json}"

# The Athena configuration.  auto, c, math and bv are the integers Auto, Wrapping, Mathematical and
# Bit_vector, each with signed overflow undefined and the execution stopped at undefined behaviour
# (SV-COMP's reading), every field written so that a change of CoAR's defaults reaches no answer.
# direct_wrap_reduction Remainder passes no override, so the frontend file's own wrap_reduction (One_period,
# below) stands under every --integers: CoAR's default Unguarded_only, which would act under c, means the same
# but on the no-overflow tasks lost two answers and gained three over three runs a side, and slowed some
# (float-benchs/water_pid from about 20 s to 171-628 s), so the competition route keeps its own form.  c
# converts again with bv after an Int refusal (auto chooses bv itself).  The direct frontend's reading
# goes to CoAR as a configuration file with the task's data model, the same readings and the
# floating-point reading (with bv the floating-point reading only, every other field at its default); for every
# property, on either reading, the two choices below that keep the problem small.
route=Llvm2lts; [[ $frontend == direct ]] && route=Direct
case $integers in
    auto ) ints=Auto; fallback=No_fallback; reading=Mathematical ;;
    c ) ints=Wrapping; fallback=Bit_vector_fallback; reading=Wrap_unsigned ;;
    math ) ints=Mathematical; fallback=No_fallback; reading=Mathematical ;;
    bv ) ints=Bit_vector; fallback=No_fallback; reading="" ;;
esac
# With bv only the floating-point reading is given, every other field at its default.  The cut points
# stay LLVMFront's default (with a witness asked for, LLVMFront keeps every loop head, where a witness
# places a loop's invariants), except for unreach-call with a witness, below
llvmfront=""
if [[ $frontend == direct ]]; then
    # For every property, the problem is kept small: Ptr2Arr's p2a_* helpers, called at nearly
    # every memory access, are inlined (otherwise each call is a universally quantified post-state over
    # every region array), and a choice between two values is one conditional term (Ite) rather than the
    # continuation copied for each side (Split), which multiplies on a chain of conversions.  On the
    # baseline's MuVal timeouts this took a 2.6 MB problem to 18 KB and a 141 MB one to 3.4 MB; the program's
    # own functions stay calls, so a witness still locates its loops.  CoAR's defaults are not changed.
    # Programs that create threads take Ite too.  Under Ite a nondeterministic Boolean choice stays a
    # quantifier over a Boolean (forall n:bool, passing "if n then 1 else 0"), which MuVal's ground solve
    # declined, so on pthread-wmm's unreach-call tasks answers found in about 16 s under Split became
    # timeouts at 60 s; the MuVal configurations now expand such quantifiers there (finite_binder_combos),
    # and the 14 tasks are answered under Ite as under Split.
    small_problem=', "signedness_conversion": ["Ite"], "conditional_value": ["Ite"], "passes": { "inline_helpers": true }'
    # For unreach-call and no-overflow a conditional value is named instead (Named: a quantified variable x
    # with the guard x = ite(c, a, b)), and those properties' MuVal configurations set definitional_binders_subst,
    # which substitutes such definitions back by the one-point rule after the counterexample search and before
    # solving.  The counterexample search then has one variable per choice to fix, and everything after it
    # receives Ite's problem itself (the same formula with the same variable names).  The pairing ran the whole
    # SV-COMP C set (both properties, witnesses asked for) with no wrong answer it caused.
    case $property in
        unreach-call | no-overflow )
            small_problem=', "signedness_conversion": ["Named"], "conditional_value": ["Named"], "passes": { "inline_helpers": true }' ;;
    esac
    # unreach-call with a witness takes the loop heads as its cut points (Back_edges), not LLVMFront's feedback
    # set with the loop heads kept beside it: on nonlinear loops (nla-digbench-scaling/geo2-ll_unwindbound2, a
    # geometric series under a bounded counter; float-benchs/interpolation) the feedback set's problem was not
    # answered in 900 s, three runs of three, where the loop-head one is answered TRUE in 12 s and 103 s with
    # its witness.  Any set of points that every cycle passes is a sound choice, so this changes no answer's
    # meaning; the other properties keep the feedback set.
    if $witness_output && [[ $property == unreach-call ]]; then
        small_problem="$small_problem, \"cut_points\": [\"Back_edges\"]"
    fi
    # For every property, a reduction modulo 2^32 that Ptr2Arr places (integers auto) around a value known to lie
    # within one period of the type's range -- __VERIFIER_nondet_int() assigned to an unsigned variable, a counter
    # plus or minus one -- is written as a choice between two linear terms (wrap_reduction One_period), not as a
    # remainder: the same value on that interval, so no answer's meaning changes.  On loops-crafted-1/sumt5 the
    # remainder of the nondet's conversion kept MuVal in its refutation loop for 900 s; with the choice it is TRUE in 3 s.
    small_problem="$small_problem, \"wrap_reduction\": [\"One_period\"]"
    # LLVMFRONT_FIELDS (environment, empty by default): further LLVMFront fields as JSON members, e.g.
    # '"cut_points": ["Back_edges"]', appended to the members above.  A field the members above already set
    # (conditional_value, signedness_conversion, passes) would appear twice in the file; replace small_problem
    # through the script instead.
    [[ -n ${LLVMFRONT_FIELDS:-} ]] && small_problem="$small_problem, $LLVMFRONT_FIELDS"
    if [[ -n $reading ]]; then
        printf '{ "ub_reading": ["Stop_path"], "int_reading": ["%s"], "signed_overflow": ["Undefined"], "data_model": ["%s"], "float_reading": ["%s"]%s }\n' \
            "$reading" "$data_model" "$float_reading" "$small_problem" > "$work/llvmfront.json"
    else
        printf '{ "float_reading": ["%s"]%s }\n' "$float_reading" "$small_problem" > "$work/llvmfront.json"
    fi
    llvmfront="\"llvmfront\": \"$work/llvmfront.json\", "
fi
# The intermediate files are kept in $work/steps when the witness needs the Ptr2Arr record or KEEP_WORK=1
keep=""
if $witness_output || [[ "${KEEP_WORK:-0}" == 1 ]]; then keep=", \"work_dir\": \"$work/steps\""; fi
# Eva's budget and level, when the environment gives them
eva_fields=""
[[ -n ${P2A_AUTO_TIMEOUT:-} ]] && eva_fields+=", \"eva_timeout_s\": $P2A_AUTO_TIMEOUT"
[[ -n ${P2A_EVA_PRECISION:-} ]] && eva_fields+=", \"eva_precision\": $P2A_EVA_PRECISION"
# With a witness asked for on the direct route, LLVMFront keeps the map from the loop heads to the C
# program and CoAR prints the certificate's lines after the verdict, which MuVal's witness
# configuration returns
# A declared-only function is declined and a declared-only __VERIFIER_assume(0) loops forever, written
# out so that a change of CoAR's defaults reaches no competition answer: SV-COMP's rules say every
# non-standard function is defined, and that such an assume "loops forever".
witness_field=""
if $witness_output && [[ $frontend == direct ]]; then
    witness_field=', "witness": true'
    [[ -n $MUVAL_CONFIG_GIVEN ]] || MUVAL_CONFIG="${muval_config_stem}_witness.json"
fi
printf '["Athena", {"route": ["%s"], "integers": ["%s"], "signed_overflow": ["Undefined"], "undefined_behaviour": ["Path_stops"], "external_calls": ["External_refused"], "assume": ["Assume_loops"], "bv_fallback": ["%s"], "direct_wrap_reduction": ["Remainder"], %s"regions": ["Unbounded_regions"], "allocation_counter": ["Stopping_but_termination"], "hoist": ["Hoisted"], "memory": ["Assumed_safe"], "memtrack": ["Nonterminating_too"], "memtrack_guess": ["By_component"], "allocation": ["May_fail"], "print_strings": ["Skip_outside_safety"], "clang_flags": ["-fbracket-depth=4096"], "solver": ["Filename", "%s"], "clang": "%s", "framac_share": "%s"%s%s%s}]\n' \
    "$route" "$ints" "$fallback" "$llvmfront" "$MUVAL_CONFIG" "$CLANG19" "$FRAMAC_SITE_SHARE" "$eva_fields" "$keep" "$witness_field" > "$work/athena.json"

# Starts CoAR on the Athena configuration $1 in the background, its standard output to $2, its standard error
# to $2.err (copied to this script's standard error when the run ends: MuVal's certificate lines, which
# include the error event it reached, go there when the witness lines are written), and $2.done
# created when it ends; coar_pid is the run's session (setsid without a fork: a background job of this
# non-interactive script leads no process group), so that the run and the solvers it started can be
# stopped together.
start_coar() {
    debug_log "invoke CoAR (Athena, $route, $ints, -p $problem, $1)"
    rm -f "$2.done"
    setsid bash -c 'cd "$1" && env LD_LIBRARY_PATH="$2" "$3" -c "$4" -p "$5" --c-data-model "$6" "$7" > "$8" 2> "$8.err"; cat "$8.err" >&2; : > "$8.done"' \
        _ "$WORKING_DIR" "$COAR_LD_LIBRARY_PATH${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" "$COAR_EXE" "$1" "$problem" \
        "$data_model" "$src" "$2" &
    coar_pid=$!
    coar_sessions+=("$coar_pid")
}

# Sets r to the verdict in CoAR's output $1 (YES, NO, MAYBE or empty); the verdict is CoAR's first line
# that is one, and the lines after it, the witness's, go to $witness_lines; $reached_from is $1.err, where
# MuVal's line for the error event reached is looked for.
read_verdict() {
    reached_from="$1.err"
    tr -d '\r' < "$1" > "$work/answer"
    local verdict_line
    verdict_line=$(grep -n -m 1 -x -E 'YES|NO|MAYBE' "$work/answer" || true)
    r="${verdict_line#*:}"
    : > "$witness_lines"
    if [[ -n $verdict_line ]]; then tail -n +"$(( ${verdict_line%%:*} + 1 ))" "$work/answer" > "$witness_lines"; fi
}

# Runs CoAR on the Athena configuration $1 to its end and sets r and $witness_lines (read_verdict)
run_coar() {
    start_coar "$1" "$work/answer.raw"
    wait "$coar_pid" || true
    read_verdict "$work/answer.raw"
}

# A NO of valid-memsafety must say which check is violated: SV-COMP scores a FALSE only with the
# sub-property its task names.  On the direct route the first run gives each check's violation an error
# event of its own (memsafety_target Labelled), and when MuVal's certificate has a violation path, CoAR
# prints (error-event "<check>") for the event the path ends in: that check is the answer.  The line is
# taken out of the witness lines, which athena-witness reads.  Without a path, MuVal's witness configuration
# for valid-memsafety (error_reached) still names the error-event predicate it reached, on CoAR's standard
# error: (error-reached Error_event_<check>__<n> (evidence <e>)).  With evidence replayed (a replayed path's
# last event) or ground-leaf (a leaf of the exact refutation tree of the finite reachable part) the event is
# reached and its check is the answer; refutation-leaf is read off the refutation of the optimised problem and
# nothing has checked it, so it only puts its check first in the reruns below.  Otherwise (neither line,
# which a witness run alone asks for, or a label that is no sub-property: an exhausted region, an
# uninitialised read) the checks are asked one at a time (memsafety_target), each with its own marker as the
# error and the other two checks' violations ending the execution: a NO then means some execution's first
# violation is of that check, which is the sub-property to answer.  valid-deref first, as most violations
# are; the first NO decides.  When none says NO (each run either proves its check or gives up, or the
# caller's limit stops it), the answer stays FALSE(valid-memsafety), which scores as unknown.
memsafety_subproperty() {
    local sub target saved="$work/witness.lines.any" label reached evidence order="valid-deref valid-memtrack valid-free"
    local base=${1:-$work/athena.json}
    label=$(sed -n 's/^(error-event "\([^"]*\)")$/\1/p' "$witness_lines" | head -n 1)
    sed -i '/^(error-event /d' "$witness_lines"
    debug_log "error event of the path: ${label:-none}"
    case $label in
        valid_deref ) finish "FALSE(valid-deref)" ;;
        valid_free ) finish "FALSE(valid-free)" ;;
        valid_memtrack ) finish "FALSE(valid-memtrack)" ;;
    esac
    reached=$(sed -n 's/^(error-reached |\{0,1\}Error_event_\([A-Za-z0-9_]*\)__[0-9]*|\{0,1\} (evidence \([a-z-]*\)))$/\1 \2/p' \
        "$reached_from" 2> /dev/null | head -n 1 || true)
    evidence=${reached#* }; reached=${reached%% *}
    debug_log "error event reached: ${reached:-none} (${evidence:-no evidence})"
    case $evidence in
        replayed | ground-leaf )
            case $reached in
                valid_deref ) finish "FALSE(valid-deref)" ;;
                valid_free ) finish "FALSE(valid-free)" ;;
                valid_memtrack ) finish "FALSE(valid-memtrack)" ;;
            esac ;;
        refutation-leaf )
            case $reached in
                valid_free ) order="valid-free valid-deref valid-memtrack" ;;
                valid_memtrack ) order="valid-memtrack valid-deref valid-free" ;;
            esac ;;
    esac
    cp "$witness_lines" "$saved"
    for sub in $order; do
        case $sub in
            valid-deref ) target=Valid_deref ;;
            valid-memtrack ) target=Valid_memtrack ;;
            valid-free ) target=Valid_free ;;
        esac
        sed "s/}]\$/, \"memsafety_target\": [\"$target\"]}]/" "$base" > "$work/athena_$sub.json"
        run_coar "$work/athena_$sub.json"
        debug_log "$sub: ${r:-no answer}"
        [[ $r == NO ]] && finish "FALSE($sub)"
    done
    cp "$saved" "$witness_lines"
}

# A non-termination witness needs a cycle, which MuVal finds by searching the problem it received for a
# lasso.  The program's own functions stay calls (above), and through a call the search must either unfold
# every callee's summary, which on product-lines' event loops (a loop calling ten small functions per round)
# exceeds its size budget before a round closes, or follow one application at a time, which a call (the
# callee's summary and the continuation) is not.  So after a NO of termination whose lines carry no cycle,
# CoAR is run again with every non-recursive call inlined, for the witness alone: its NO with a cycle replaces
# the lines, anything else (no answer within WITNESS_RERUN_S seconds, default 30, or no cycle) leaves the
# first run's.  The answer is the first run's either way.  On minepump_spec4_product52 the inlined run gave
# a lasso in 3.4 s that both validators confirmed, where the first run's search gave up.
#
# The rerun comes after the verdict is decided, so it is bounded by the processor-time deadline as it runs
# (bounded_rerun); stopped or not started, it leaves the first run's lines, as after a rerun that found no
# cycle.
termination_cycle_rerun() {
    $witness_output && [[ $frontend == direct ]] || return 0
    grep -q '^(cycle ' "$witness_lines" && return 0
    local lf="$work/llvmfront_inline.json" cfg="$work/athena_inline.json" saved="$work/witness.lines.first"
    sed 's/"passes": { /"passes": { "inline": true, /' "$work/llvmfront.json" > "$lf"
    sed -e "s#\"llvmfront\": \"$work/llvmfront.json\"#\"llvmfront\": \"$lf\"#" \
        -e "s#\"work_dir\": \"$work/steps\"#\"work_dir\": \"$work/steps_inline\"#" "$work/athena.json" > "$cfg"
    cp "$witness_lines" "$saved"
    bounded_rerun "$cfg" "$work/answer_inline.raw" "${WITNESS_RERUN_S:-30}" || return 0
    read_verdict "$work/answer_inline.raw"
    debug_log "inlined rerun for a cycle: ${r:-no answer}"
    if [[ $r == NO ]] && grep -q '^(cycle ' "$witness_lines"; then steps_dir="$work/steps_inline"; return 0; fi
    cp "$saved" "$witness_lines"
}

first_config="$work/athena.json"
if [[ $property == valid-memsafety && $frontend == direct ]]; then
    first_config="$work/athena_labelled.json"
    sed 's/}]$/, "memsafety_target": ["Labelled"]}]/' "$work/athena.json" > "$first_config"
fi

# For valid-memsafety and valid-memcleanup on the direct route, a second run beside the first one places the
# memtrack (memcleanup) check only where an execution ends (memtrack Halting) and is believed only when it
# says NO.  Its check points are a subset of the first run's, which also checks at every function entry and
# loop head for the executions that never end, so a violation it finds is one of the first run's: its NO
# is sound, and its YES, which says nothing of the executions that never end, is ignored.  The extra check
# points are what make a leak slow to find: every one is a loop over the block table that MuVal must
# consider on its way to a violation, so on a leaking program the first run took 60 to 120 s or ran out of
# memory where the Halting run said NO in 1 to 20 s (ldv-memsafety memleaks_test7-1: 1.2 s against a
# timeout).  For valid-memsafety it asks memtrack alone (memsafety_target Valid_memtrack, the other checks'
# violations ending the execution), so its NO is FALSE(valid-memtrack); the other checks are the same in both
# runs and the first run finds them.  The two run at once rather than one after the other, since each run
# spends its first seconds in Ptr2Arr and Eva and a budget for the Halting run alone would be taken from
# every task's first run.  HALTING_RUN=0 turns it off.
# In a program that creates threads, the Halting run asks every check (memsafety_target Labelled), and its NO
# goes to memsafety_subproperty, reruns included, on the Halting configuration.  There the first run's
# memtrack checks at the loop heads, function entries and blocking calls of every thread multiply the
# interleavings MuVal must consider on its way to any violation: on pthread/bigshot_s2 the first run gave no
# answer in 60 s, while the run without memtrack said NO (an unchecked NULL from malloc) in 10 s.  A
# violation of a check the two runs share is one of the first run's, so the NO stays sound.
# (a call, not the declaration a header brings: that one names pthread_t * among its parameters)
threaded=false
grep -E 'pthread_create[[:space:]]*\(' "$src" | grep -qvE '^[[:space:]]*extern|pthread_t[[:space:]]*\*' && threaded=true
side_pid=""
if [[ ($property == valid-memsafety || $property == valid-memcleanup) && $frontend == direct && ${HALTING_RUN:-1} == 1 ]]; then
    side_config="$work/athena_halting.json"
    side_base="$work/athena_halting_base.json"
    side_target=""
    if [[ $property == valid-memsafety ]]; then
        if $threaded; then side_target=', "memsafety_target": ["Labelled"]'
        else side_target=', "memsafety_target": ["Valid_memtrack"]'; fi
    fi
    sed -e 's/"memtrack": \["Nonterminating_too"\]/"memtrack": ["Halting"]/' \
        -e "s#\"work_dir\": \"$work/steps\"#\"work_dir\": \"$work/steps_halting\"#" "$work/athena.json" > "$side_base"
    sed -e "s/}]\$/$side_target}]/" "$side_base" > "$side_config"
    start_coar "$side_config" "$work/answer_halting.raw"
    side_pid=$coar_pid
fi
start_coar "$first_config" "$work/answer.raw"
main_pid=$coar_pid
while [[ -n $side_pid && ! -e $work/answer.raw.done ]]; do
    if [[ -e $work/answer_halting.raw.done ]]; then
        wait "$side_pid" || true
        read_verdict "$work/answer_halting.raw"
        debug_log "Halting run: ${r:-no answer}"
        if [[ $r == NO ]]; then
            kill -KILL -- "-$main_pid" 2>/dev/null || true
            wait "$main_pid" || true
            steps_dir="$work/steps_halting"
            if [[ $property == valid-memsafety ]] && $threaded; then
                memsafety_subproperty "$side_base"
                finish "FALSE(valid-memsafety)"
            fi
            [[ $property == valid-memsafety ]] && finish "FALSE(valid-memtrack)"
            finish "FALSE($property)"
        fi
        side_pid=""
        break
    fi
    sleep 0.1
done
if [[ -n $side_pid ]]; then kill -KILL -- "-$side_pid" 2>/dev/null || true; wait "$side_pid" || true; fi
wait "$main_pid" || true
read_verdict "$work/answer.raw"
case "$r" in
    YES ) finish TRUE ;;
    NO ) [[ $property == valid-memsafety ]] && memsafety_subproperty
         [[ $property == termination ]] && termination_cycle_rerun
         finish "FALSE($property)" ;;
    * ) answer_unknown "CoAR gave ${r:-no answer}" ;;
esac
