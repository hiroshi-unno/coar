#!/bin/bash
# Runs Athena on one C program and prints its answer.  Run inside the container of compose.yaml:
#   docker exec -it athena-solver-1 script/athena/run.sh [options] INPUT
#
# usage: script/athena/run.sh [options] INPUT
#   INPUT                 a C file (.c or .i), or an SV-COMP task definition (.yml), which gives the input,
#                         its data model, and the expected verdict (printed to stderr beside the answer);
#                         a relative path is read from /root/coar, where benchmarks/ is this checkout's
#   --property P          the property: unreach-call, termination, no-overflow, valid-memsafety,
#                         valid-memcleanup, no-data-race, or a .prp file.  Required for a C file; for a
#                         task, needed only when it has more than one property
#   --witness             also write witness.yml (SV-COMP's format) into the output directory
#   --out DIR             the output directory: the witness, and with --keep the intermediate files
#                         (default: results/, the host's result directory)
#   --keep                keep the intermediate files (Ptr2Arr's output and record, the IR, the Athena and
#                         LLVMFront configurations, CoAR's raw answer) in a fresh directory under DIR
#   --timeout S           wall-clock limit in seconds (default 900)
#   --mem SIZE            memory limit of the run (default 8G; K, M, G, T suffixes), as ulimit -v
#   --no-cap              no limit of the run's own (the container's limit still holds)
#   --data-model M        ILP32 or LP64 (default: the task's, else LP64)
#   --integers I          auto, c, math or bv (default: auto, and c for no-overflow)
#   --frontend F          direct (default) or llvm2lts
#   --floats F            exact (default), havoc or refuse
#   --debug               the wrapper's progress on stderr
#
# The answer is one line on stdout, SV-COMP's: TRUE, FALSE(<property>) or UNKNOWN; or TIMEOUT,
# OUT_OF_MEMORY when a limit stopped the run, KILLED(<exit status>) when something else did.  Diagnostics
# go to stderr.  Exit status 0 when an answer was printed, 2 for a usage error, 124 for TIMEOUT, 137 for
# OUT_OF_MEMORY, the run's own otherwise.
#
# The answer is the image's SV-COMP wrapper's (/opt/coar/helpers/solver_llvm2lts.sh, called unchanged):
# this script gives it the property file and the limits, so that an answer is the one the competition
# archive built from the image's commit would give.

set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/common.sh"

usage() { sed -n '2,/^$/s/^# \{0,1\}//p' "${BASH_SOURCE[0]}" >&2; exit 2; }

property=""
witness=false
out_dir=""
keep=false
time_limit=900
mem=8G
cap=true
data_model=""
wrapper_opts=()
input=""
while (( $# > 0 )); do
    case $1 in
        --property ) property=${2:?}; shift 2 ;;
        --property=* ) property=${1#*=}; shift ;;
        --witness ) witness=true; shift ;;
        --out ) out_dir=${2:?}; shift 2 ;;
        --out=* ) out_dir=${1#*=}; shift ;;
        --keep ) keep=true; shift ;;
        --timeout ) time_limit=${2:?}; shift 2 ;;
        --timeout=* ) time_limit=${1#*=}; shift ;;
        --mem ) mem=${2:?}; shift 2 ;;
        --mem=* ) mem=${1#*=}; shift ;;
        --no-cap ) cap=false; shift ;;
        --data-model ) data_model=${2:?}; shift 2 ;;
        --data-model=* ) data_model=${1#*=}; shift ;;
        --integers | --frontend | --floats ) wrapper_opts+=("$1=${2:?}"); shift 2 ;;
        --integers=* | --frontend=* | --floats=* ) wrapper_opts+=("$1"); shift ;;
        --debug ) wrapper_opts+=(--debug-mode); shift ;;
        -h | --help ) usage ;;
        -* ) echo "error: unknown option: $1" >&2; usage ;;
        * ) [[ -z $input ]] || { echo "error: more than one input: $input, $1" >&2; exit 2; }
            input=$1; shift ;;
    esac
done
[[ -n $input ]] || usage
athena_check_container || exit 2
[[ -f $input ]] || { echo "error: no such file: $input" >&2; exit 2; }
[[ $time_limit =~ ^[0-9]+$ ]] || { echo "error: --timeout takes whole seconds: $time_limit" >&2; exit 2; }
mem_kib=$(athena_size_kib "$mem")
[[ -n $mem_kib ]] || { echo "error: --mem takes a size such as 8G: $mem" >&2; exit 2; }

# A task definition gives the program, its data model and the expected verdicts
expected="-"
subproperty="-"
case $input in
    *.yml )
        info=$(python3 -I "$ATHENA_SCRIPT_DIR/task_info.py" "$input") || exit 2
        src=$(awk -F'\t' '$1 == "input" { print $2 }' <<< "$info")
        [[ -n $data_model ]] || data_model=$(awk -F'\t' '$1 == "data_model" { print $2 }' <<< "$info")
        task_props=$(awk -F'\t' '$1 == "property" { print $2 }' <<< "$info")
        if [[ -z $property ]]; then
            if [[ $(grep -c . <<< "$task_props") -ne 1 ]]; then
                echo "error: $input has the properties" $task_props "; choose one with --property" >&2
                exit 2
            fi
            property=$task_props
        fi
        line=$(awk -F'\t' -v p="${property##*/}" '$1 == "property" && ($2 == p || $2 ".prp" == p) { print $3 "\t" $4 }' <<< "$info")
        if [[ -n $line ]]; then expected=${line%%$'\t'*}; subproperty=${line#*$'\t'}; fi
        ;;
    *.c | *.i ) src=$input ;;
    * ) echo "error: the input must be .c, .i or .yml: $input" >&2; exit 2 ;;
esac
[[ -f $src ]] || { echo "error: no such file: $src" >&2; exit 2; }
src=$(realpath -- "$src")
[[ -n $property ]] || { echo "error: --property is required for a C file (one of: $ATHENA_PROPERTIES)" >&2; exit 2; }
[[ -n $data_model ]] && wrapper_opts+=("--data-model=$data_model")

out_dir=${out_dir:-$ATHENA_RESULTS_DIR}
new_out=false; [[ -d $out_dir ]] || new_out=true
mkdir -p "$out_dir"
out_dir=$(realpath -- "$out_dir")
$new_out && athena_give_back "$out_dir"
# The property file: a .prp file as given, a name written from SV-COMP's text
scratch=$(mktemp -d "${TMPDIR:-/tmp}/athena_run.XXXXXX")
run_pid=""
tee_pid=""
# When stopped, the run is stopped through timeout, which passes the signal on to the wrapper, whose own
# clean-up stops CoAR (which it starts in sessions of their own, out of reach of a process-group kill)
stop() {
    [[ -n $run_pid ]] && kill -TERM "$run_pid" 2> /dev/null && wait "$run_pid" 2> /dev/null
    [[ -n $tee_pid ]] && wait "$tee_pid" 2> /dev/null
    exit 130
}
trap 'rm -rf "$scratch"' EXIT
trap stop INT TERM
if [[ $property == *.prp ]]; then
    [[ -f $property ]] || { echo "error: no such file: $property" >&2; exit 2; }
    prp=$(realpath -- "$property")
else
    prp="$scratch/$property.prp"
    athena_write_prp "$property" "$prp" \
        || { echo "error: unknown property: $property (one of: $ATHENA_PROPERTIES)" >&2; exit 2; }
fi

# The wrapper's work directory is a fresh one under TMPDIR, removed at its end unless KEEP_WORK=1
work_env=()
keep_dir=""
if $keep; then
    stem=$(basename -- "$src"); stem=${stem%.*}
    keep_dir=$(mktemp -d "$out_dir/work_${stem}_${property##*/}.XXXXXX")
    work_env=(TMPDIR="$keep_dir" KEEP_WORK=1)
    echo "intermediate files: $keep_dir" >&2
fi
$witness && wrapper_opts+=(--witness)

if [[ $expected != - ]]; then
    shown=$expected; [[ $subproperty != - ]] && shown+=" ($subproperty)"
    echo "expected: $shown" >&2
fi

# The limits.  timeout sends TERM, on which the wrapper stops CoAR's sessions itself, and KILL 10 s later.
# The memory limit is ulimit -v on the wrapper and everything it starts: an allocation past it fails, and
# CoAR stops with OCaml's "Out of memory" on stderr, which the wrapper turns into UNKNOWN; that message
# is how such an UNKNOWN is told apart below.  The address space, not the resident memory, is limited;
# on the SV-COMP tasks tried, CoAR's address space stayed within 8 GiB wherever its memory did.
answer_file="$scratch/answer"
err_file="$scratch/stderr"
# stderr goes both to this script's stderr and to a file the memory check reads, through a fifo.  The run
# is a background job waited for, since bash runs a trap only once a foreground command has ended.  Whether
# the time limit stopped the run is read from the clock: the image's timeout (uutils coreutils 0.2.2 on
# Ubuntu 25.10) exits 125, not GNU's 124, when it stops its command.
mkfifo "$scratch/stderr.fifo"
tee "$err_file" < "$scratch/stderr.fifo" >&2 &
tee_pid=$!
started=$SECONDS
(
    cd "$out_dir"
    if $cap; then ulimit -v "$mem_kib"; fi
    exec timeout -k 10 -s TERM "$time_limit" env ${work_env[@]+"${work_env[@]}"} "$ATHENA_WRAPPER" \
        "--property=$prp" ${wrapper_opts[@]+"${wrapper_opts[@]}"} "$src"
) > "$answer_file" 2> "$scratch/stderr.fifo" &
run_pid=$!
rc=0
wait "$run_pid" || rc=$?
run_pid=""
wait "$tee_pid" || true
tee_pid=""
timed_out=false
(( rc == 124 || SECONDS - started >= time_limit )) && timed_out=true

$witness && [[ -e $out_dir/witness.yml ]] && athena_give_back "$out_dir/witness.yml"
[[ -n $keep_dir ]] && athena_give_back "$keep_dir"

answer=$(tail -n 1 "$answer_file")
oom=false
if [[ -z $answer || $answer == UNKNOWN ]] \
    && grep -qE 'Out of memory|Fatal error: allocation failure|std::bad_alloc' "$err_file"; then
    oom=true
fi
if [[ -z $answer || $answer == UNKNOWN ]] && $timed_out; then
    echo TIMEOUT; exit 124
elif $oom; then
    echo OUT_OF_MEMORY; exit 137
elif [[ -z $answer ]]; then
    echo "KILLED($rc)"; exit "$(( rc == 0 ? 1 : rc ))"
fi
echo "$answer"
exit "$rc"
