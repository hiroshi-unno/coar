#!/bin/bash
# Runs Athena on many tasks (run.sh on each) and scores the answers against the expected verdicts.  Run
# inside the container of compose.yaml, in the background:
#   docker exec -d athena-solver-1 script/athena/batch.sh -o results/NAME [options] INPUT...
#
# usage: script/athena/batch.sh -o OUT [options] INPUT...
#   INPUT                 SV-COMP task definitions (.yml), C files (.c, .i, with --property), SV-COMP
#                         .set files (each line a glob of .yml files relative to the .set file), or
#                         @FILE, a file with one input per line
#   -o, --out OUT         the result directory, created; it must not exist yet unless --resume.  Under
#                         results/ it is on the host (ATHENA_RESULTS); anywhere else it is lost with the
#                         container
#   -j, --jobs N          runs at once (default 2); each may take up to --mem of memory, and all of them
#                         together at most the container's (ATHENA_MEM_LIMIT)
#   --property P          run only this property (default: every property a task names that Athena
#                         takes); required for a C file
#   --timeout S, --mem SIZE, --witness, --keep, --data-model M, --integers I, --frontend F,
#   --floats F            passed to run.sh for every run
#   --resume              skip the runs that already have an answer in OUT
#
# OUT holds runs/<n>/ per run (answer, stderr, the witness, the intermediate files with --keep),
# results.tsv (task, property, expected, answer, score, seconds) and summary.txt, whose last line is DONE.
# The score is SV-COMP's reading of an answer: correct, wrong, or unknown (UNKNOWN, TIMEOUT, KILLED,
# OUT_OF_MEMORY, an expected verdict that is not given, and FALSE(valid-memsafety), which does not name the
# sub-property).
#
# OUT/batch.log is the progress, one line per run; OUT/batch.pid is the batch's process group, which
# stops it with every run it started:
#   docker exec athena-solver-1 bash -c 'kill -TERM -$(cat results/NAME/batch.pid)'
# The files in OUT are given to the owner of the host's result directory at the end.

set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/common.sh"

usage() { sed -n '2,/^$/s/^# \{0,1\}//p' "${BASH_SOURCE[0]}" >&2; exit 2; }
args=("$@")

out=""
jobs=2
property=""
resume=false
run_opts=()
inputs=()
while (( $# > 0 )); do
    case $1 in
        -o | --out ) out=${2:?}; shift 2 ;;
        -j | --jobs ) jobs=${2:?}; shift 2 ;;
        --property ) property=${2:?}; shift 2 ;;
        --resume ) resume=true; shift ;;
        --timeout | --mem | --data-model | --integers | --frontend | --floats ) run_opts+=("$1" "${2:?}"); shift 2 ;;
        --witness | --keep ) run_opts+=("$1"); shift ;;
        -h | --help ) usage ;;
        -* ) echo "error: unknown option: $1" >&2; usage ;;
        * ) inputs+=("$1"); shift ;;
    esac
done
[[ -n $out ]] || { echo "error: -o OUT is required" >&2; usage; }
(( ${#inputs[@]} > 0 )) || usage
if [[ -e $out ]] && ! $resume; then echo "error: $out exists (use --resume to continue it)" >&2; exit 2; fi
athena_check_container || exit 2
# The batch leads a process group of its own, which batch.pid names (see the head of this file)
if [[ $(ps -o pgid= -p $$ | tr -d ' ') != "$$" ]]; then exec setsid "$0" "${args[@]}"; fi
mkdir -p "$out/runs"
out=$(realpath -- "$out")
echo $$ > "$out/batch.pid"
# A stopped batch also leaves its files to the host's user (bash runs this once xargs, stopped with it, ends)
trap 'athena_give_back "$out"; exit 143' TERM
trap 'athena_give_back "$out"; exit 130' INT
exec 2> >(tee -a "$out/batch.log" >&2)

# The tasks, one absolute path per line
expand() {
    local a=$1 line dir
    case $a in
        @* ) while IFS= read -r line || [[ -n $line ]]; do [[ -n $line && $line != \#* ]] && expand "$line"; done < "${a#@}" ;;
        *.set )
            dir=$(cd "$(dirname -- "$a")" && pwd)
            while IFS= read -r line || [[ -n $line ]]; do
                [[ -z $line || $line == \#* ]] && continue
                # shellcheck disable=SC2086  # the line is a glob
                ( cd "$dir" && compgen -G "$line" | sed "s#^#$dir/#" ) || true
            done < "$a" ;;
        * ) realpath -- "$a" ;;
    esac
}
: > "$out/tasks.txt.new"
for a in "${inputs[@]}"; do expand "$a" >> "$out/tasks.txt.new"; done
sort -u "$out/tasks.txt.new" > "$out/tasks.txt"; rm -f "$out/tasks.txt.new"

# The runs, one per task and property: n, task, property, expected, subproperty
: > "$out/runs.tsv"
n=0
while IFS= read -r task; do
    case $task in
        *.yml )
            info=$(python3 -I "$ATHENA_SCRIPT_DIR/task_info.py" "$task") || { echo "skipped: $task" >&2; continue; }
            while IFS=$'\t' read -r _ name exp sub; do
                [[ " $ATHENA_PROPERTIES " == *" $name "* ]] || continue
                [[ -z $property || $property == "$name" ]] || continue
                n=$((n + 1)); printf '%d\t%s\t%s\t%s\t%s\n' "$n" "$task" "$name" "$exp" "$sub" >> "$out/runs.tsv"
            done < <(grep '^property' <<< "$info")
            ;;
        * )
            [[ -n $property ]] || { echo "skipped (no --property): $task" >&2; continue; }
            n=$((n + 1)); printf '%d\t%s\t%s\t-\t-\n' "$n" "$task" "$property" >> "$out/runs.tsv"
            ;;
    esac
done < "$out/tasks.txt"
total=$n
echo "$total runs of $(wc -l < "$out/tasks.txt") tasks, $jobs at once" >&2

# One run: its directory holds answer, stderr, seconds and (with --witness) witness.yml
one() {
    local n=$1 task=$2 prop=$3 dir="$out/runs/$1" start rc=0
    if $resume && [[ -s $dir/answer ]]; then return 0; fi
    rm -rf "$dir"; mkdir -p "$dir"
    start=$(date +%s%N)
    "$ATHENA_SCRIPT_DIR/run.sh" --out "$dir" --property "$prop" ${run_opts[@]+"${run_opts[@]}"} "$task" \
        > "$dir/answer.tmp" 2> "$dir/stderr" || rc=$?
    echo "$rc" > "$dir/rc"
    awk -v a="$start" -v b="$(date +%s%N)" 'BEGIN { printf "%.1f\n", (b - a) / 1e9 }' > "$dir/seconds"
    mv "$dir/answer.tmp" "$dir/answer"
    echo "[$n] $(head -n 1 "$dir/answer") $prop $(basename -- "$task")" >&2
}
export -f one
export out resume ATHENA_SCRIPT_DIR
export RUN_OPTS="${run_opts[*]+${run_opts[*]}}"
# xargs runs a fresh bash, which gets the options again from RUN_OPTS (none of them holds a space)
cut -f1-3 "$out/runs.tsv" | tr '\t' '\n' | xargs -d '\n' -n 3 -P "$jobs" \
    bash -c 'run_opts=(); [[ -n $RUN_OPTS ]] && read -r -a run_opts <<< "$RUN_OPTS"; one "$@"' _

# The score of each run, as SV-COMP reads it
score() {
    local exp=$1 sub=$2 ans=$3
    case $exp:$ans in
        -:* ) echo unknown ;;
        true:TRUE ) echo correct ;;
        false:TRUE | true:FALSE* ) echo wrong ;;
        false:"FALSE(valid-memsafety)" ) echo unknown ;;
        false:FALSE\(*\) )
            if [[ $sub == - || $ans == "FALSE($sub)" ]]; then echo correct; else echo wrong; fi ;;
        * ) echo unknown ;;
    esac
}
printf 'task\tproperty\texpected\tanswer\tscore\tseconds\n' > "$out/results.tsv"
while IFS=$'\t' read -r n task prop exp sub; do
    d="$out/runs/$n"
    ans=$(head -n 1 "$d/answer" 2>/dev/null || true); ans=${ans:-NONE}
    shown=$exp; [[ $sub != - ]] && shown="$exp($sub)"
    printf '%s\t%s\t%s\t%s\t%s\t%.1f\n' "$task" "$prop" "$shown" "$ans" "$(score "$exp" "$sub" "$ans")" \
        "$(cat "$d/seconds" 2>/dev/null || echo 0)" >> "$out/results.tsv"
done < "$out/runs.tsv"

{
    echo "runs: $total"
    for s in correct wrong unknown; do
        printf '%s: %d\n' "$s" "$(awk -F'\t' -v s="$s" 'NR > 1 && $5 == s' "$out/results.tsv" | wc -l)"
    done
    echo "answers:"
    awk -F'\t' 'NR > 1 { c[$4]++ } END { for (a in c) printf "  %s %d\n", a, c[a] }' "$out/results.tsv" | sort
    echo DONE
} > "$out/summary.txt"
rm -f "$out/batch.pid"
athena_give_back "$out"
cat "$out/summary.txt"
