#! /bin/bash
# Check a given SV-COMP witness against its program and property, the way SV-COMP's validation
# does, with the tools that setup.sh installed:
#   1. witnesslint (format / syntax check; SV-COMP counts a witness that fails it as invalid);
#   2. semantic validation by UAutomizer and/or CPAchecker, at the versions in versions.sh and
#      with the options fm-tools records for those versions' validation runs.
#
# usage: validate.sh [options] WITNESS PROGRAM.c PROPERTY.prp
#   WITNESS              a witness file: YAML (format 2.x) or GraphML (1.0)
#   --validator NAME     uautomizer | cpachecker | all | none  (default: all; none = lint only)
#   --timelimit SEC      CPU-time limit per validator (default: 900, SV-COMP's)
#   --arch 32bit|64bit   data model of the task (default: 32bit, i.e. ILP32)
#   --type correctness|violation
#                        witness type (default: read from the witness itself)
#   --out DIR            where each tool's full output is kept (default: ./witness-validation-<time>)
#
# Prints one line per tool, `<tool>: <result>`, and `DONE`. A validator's TRUE on a correctness
# witness (FALSE on a violation witness) is a confirmation; UNKNOWN / TIMEOUT / ERROR is not.
# Exit status: 0 when lint passed and every validator that ran confirmed the witness, 1 otherwise,
# 2 on a usage error.

set -uo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LINTER="${SCRIPT_DIR}/../sv-witness/linter/witnesslinter.py"
# shellcheck source=versions.sh
source "${SCRIPT_DIR}/versions.sh"
PY="${TOOLS_DIR}/venv/bin/python"
JAVA_BIN="${JRE_DIR}/bin"

usage() { sed -n '2,24p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//' >&2; exit 2; }

validator=all
timelimit=900
arch=32bit
wtype=""
out=""
positional=()
while (( $# > 0 )); do
    case $1 in
        --validator) validator=$2; shift 2 ;;
        --timelimit) timelimit=$2; shift 2 ;;
        --arch) arch=$2; shift 2 ;;
        --type) wtype=$2; shift 2 ;;
        --out) out=$2; shift 2 ;;
        -h|--help) usage ;;
        --*) echo "error: unknown option $1" >&2; usage ;;
        *) positional+=("$1"); shift ;;
    esac
done
(( ${#positional[@]} == 3 )) || usage
witness=$(realpath "${positional[0]}")
program=$(realpath "${positional[1]}")
property=$(realpath "${positional[2]}")
for f in "$witness" "$program" "$property"; do
    [ -f "$f" ] || { echo "error: $f not found" >&2; exit 2; }
done
case $arch in 32bit|64bit) ;; *) echo "error: --arch must be 32bit or 64bit" >&2; exit 2 ;; esac
case $validator in uautomizer|cpachecker|all|none) ;; *) echo "error: bad --validator $validator" >&2; exit 2 ;; esac
if [ ! -x "$PY" ] || [ ! -f "$LINTER" ] || [ ! -x "$JAVA_BIN/java" ] || [ ! -d "$CPACHECKER_DIR" ] \
    || [ ! -d "$UAUTOMIZER_CORRECTNESS_DIR" ] || [ ! -d "$UAUTOMIZER_VIOLATION_DIR" ]; then
    echo "error: environment missing; run ${SCRIPT_DIR}/setup.sh first" >&2; exit 2
fi

# The witness type decides both the lint expectation and the validators' mode. The format version
# is reported too, since a validator release reads only the versions that existed when it was built.
read -r detected_type wversion < <("$PY" - "$witness" <<'EOF'
import sys, yaml
path = sys.argv[1]
text = open(path, encoding="utf-8").read()
if text.lstrip().startswith("<"):
    # GraphML 1.0: <data key="witness-type">violation_witness</data>
    kind = "violation" if "violation_witness" in text else "correctness" if "correctness_witness" in text else "-"
    print(kind, "1.0")
else:
    entries = [e for e in (yaml.safe_load(text) or []) if isinstance(e, dict)]
    kinds = {e.get("entry_type") for e in entries}
    kind = ("violation" if "violation_sequence" in kinds
            else "correctness" if kinds & {"invariant_set", "loop_invariant", "location_invariant"} else "-")
    versions = sorted({str((e.get("metadata") or {}).get("format_version", "?")) for e in entries})
    print(kind, ",".join(versions) or "?")
EOF
)
[ -n "$wtype" ] || wtype=$detected_type
case $wtype in
    correctness) expected=TRUE ;;
    violation) expected=FALSE ;;
    *) echo "error: cannot tell the witness type; pass --type correctness|violation" >&2; exit 2 ;;
esac

out=${out:-"$PWD/witness-validation-$(date +%Y%m%d-%H%M%S)"}
mkdir -p "$out"
out=$(realpath "$out")
ok=true
echo "validators: $VALIDATION_COMPETITION"
echo "witness:    $wtype, format $wversion"

# 1. witnesslint
"$PY" "$LINTER" --svcomp "--expect${wtype^}Witness" --witness "$witness" "$program" > "$out/witnesslint.log" 2>&1
lint_rc=$?
if [ $lint_rc -eq 0 ]; then echo "witnesslint: PASS"; else
    echo "witnesslint: FAIL (exit $lint_rc; $out/witnesslint.log)"
    grep -E '^(WARNING|ERROR|CRITICAL)' "$out/witnesslint.log" | head -5 | sed 's/^/  /'
    ok=false
fi

# Read a validator's result and compare it with what confirms this witness type.
report() { # tool result logfile
    local tool=$1 result=$2 log=$3
    if [ -z "$result" ]; then
        # No verdict: show the tool's own error line (e.g. CPAchecker 4.0 refusing a
        # non-termination violation witness with "No target waypoint in witness V2!").
        result="ERROR: $(grep -m1 -E '^Error:|^Invalid configuration|SEVERE|Exception' "$log" | cut -c1-200)"
    fi
    if [[ $result == "$expected"* ]]; then echo "$tool: $result (confirmed)"
    else echo "$tool: $result (not confirmed; $log)"; ok=false; fi
}

# 2a. UAutomizer. Its wrapper prints `Result:` and the verdict on the next line.
if [[ $validator == all || $validator == uautomizer ]]; then
    d="$out/uautomizer"; mkdir -p "$d"
    # Correctness and violation validation are separate UAutomizer releases.
    if [ "$wtype" = correctness ]; then ua=$UAUTOMIZER_CORRECTNESS_DIR; ua_ver=$UAUTOMIZER_CORRECTNESS_VERSION
    else ua=$UAUTOMIZER_VIOLATION_DIR; ua_ver=$UAUTOMIZER_VIOLATION_VERSION; fi
    # Ultimate calls its bundled z3, cvc4 and mathsat by name, so its own directory goes on PATH.
    (cd "$d" && PATH="$ua:$JAVA_BIN:$PATH" timeout --signal=KILL "$((timelimit + 60))" \
        python3 "$ua/Ultimate.py" --full-output --spec "$property" --architecture "$arch" \
        --file "$program" --validate "$witness" --witness-type "${wtype}_witness" --witness-dir "$d" \
        > "$d/output.log" 2>&1)
    rc=$?
    result=$(grep -A1 '^Result:' "$d/output.log" | tail -1)
    [ $rc -eq 137 ] && result=TIMEOUT
    report "uautomizer $ua_ver" "$result" "$d/output.log"
fi

# 2b. CPAchecker, with fm-tools' "<version>-validation-{correctness,violation}" options.
if [[ $validator == all || $validator == cpachecker ]]; then
    d="$out/cpachecker"; mkdir -p "$d"
    cpa_opts=(--witness "$witness" "--${wtype}-witness-validation" --heap 5000m --benchmark
        --option witness.checkProgramHash=false --option cpa.predicate.memoryAllocationsAlwaysSucceed=true)
    if [ "$wtype" = violation ]; then
        cpa_opts+=(--option cpa.smg.memoryAllocationFunctions=malloc,__kmalloc,kmalloc,kzalloc,kzalloc_node,ldv_zalloc,ldv_malloc
            --option cpa.smg.arrayAllocationFunctions=calloc,kmalloc_array,kcalloc
            --option cpa.smg.zeroingMemoryAllocation=calloc,kzalloc,kcalloc,kzalloc_node,ldv_zalloc
            --option cpa.smg.deallocationFunctions=free,kfree,kfree_const)
    fi
    [ "$arch" = 32bit ] && cpa_opts+=(--32) || cpa_opts+=(--64)
    # The i386 headers setup.sh unpacked, if it had to, for CPAchecker's `cpp -m32`.
    cpp_inc=${C_INCLUDE_PATH:-}
    [ -d "$MULTILIB_DIR" ] && cpp_inc="$MULTILIB_DIR/x86_64-linux-gnu:/usr/include/x86_64-linux-gnu${cpp_inc:+:$cpp_inc}"
    (cd "$d" && PATH="$JAVA_BIN:$PATH" C_INCLUDE_PATH="$cpp_inc" timeout --signal=KILL "$((timelimit + 60))" \
        "$CPACHECKER_DIR/bin/cpachecker" "${cpa_opts[@]}" --spec "$property" \
        --timelimit "${timelimit}s" --option output.path="$d/output" "$program" > "$d/output.log" 2>&1)
    rc=$?
    result=$(sed -n 's/^Verification result: \([A-Z]*\).*/\1/p' "$d/output.log" | tail -1)
    [ $rc -eq 137 ] && result=TIMEOUT
    grep -q 'CPU-time limit of .* has elapsed' "$d/output.log" && [ "$result" = UNKNOWN ] && result="UNKNOWN (timelimit ${timelimit}s)"
    # CPAchecker's YAML reader looks the format version up in a fixed list and fails with a bare
    # NoSuchElementException on one it does not know (4.2.2 on format 2.2); say so.
    if [ -z "$result" ] && grep -q 'AutomatonWitnessV2d0Parser.parseAutomatonFile' "$d/output.log" \
        && grep -q 'NoSuchElementException' "$d/output.log"; then
        result="ERROR: witness format $wversion not supported by CPAchecker $CPACHECKER_VERSION"
    fi
    report "cpachecker $CPACHECKER_VERSION" "$result" "$d/output.log"
fi

echo "logs: $out"
echo "DONE"
$ok
