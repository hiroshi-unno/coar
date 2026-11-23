#!/usr/bin/env bash
# Checks the witness map the direct LLVM frontend builds (lib/LLVMFront,
# Translate.witness_map and concurrent_witness_map) after the passes the
# SV-COMP route runs: for each row of the table at the end of this script (an
# LLVM IR input, the LLVMFront configuration, whether a line must be present
# or absent, and an extended regular expression), the map's lines that
# LLVMFRONT_WITNESS_MAP prints on stderr must (present) or must not (absent)
# contain a line matching the expression.  The problem is printed by the
# printer configuration rather than solved, so the map is checked whatever a
# solver would answer: the invariant lines CoAR writes after a verdict show a
# point's names only when the solution keeps a conjunct over them.
#
#   script/llvmfront/check_witness_map.sh [PATTERN]
#
# PATTERN (an extended regular expression) keeps the rows whose input path
# matches it.  CoAR is the one script/llvmfront/dune.sh builds
# (_build_llvmfront/default/main.exe), run in the same development image
# (LLVMFRONT_IMAGE), two CPUs, 4 GB, 30 s per input.  Prints one line per row,
# then the count and DONE; exits 1 if a row does not hold.
#
# The inputs are clang 19 -g -O0 IR of Ptr2ArrFC's output (the .c beside each
# .ll), as the SV-COMP route compiles it; the locations in the rows are lines
# and columns of that .c.
set -uo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
image=${LLVMFRONT_IMAGE:-coar-llvm-dev:20261022}
exe=_build_llvmfront/default/main.exe
pattern=${1:-.}
[ -x "$root/$exe" ] || { echo "error: $exe not built (script/llvmfront/dune.sh)" >&2; exit 2; }

# INPUT CONFIG WANT REGEX, tab-separated.  CONFIG is witness (the witness
# setting only) or helpers (with Ptr2Arr's helpers inlined, as the SV-COMP
# route sets it); WANT is present or absent.  A map line is
#   witness-map point PRED func=F loc=L:C start=L:C before=[L:C ...] [entry] params=X=VAR,...
#   witness-map site THREAD SITE sloc=L:C before=[L:C ...] [nostep]
# with - for no location.
table() {
  cat <<'TABLE'
# inline_helpers: the inlined p2a_memset0(int i, ...) leaves the caller's i
# named at the loop head after it, and its own loop is no loop of main
test/llvmfront/inputs/witness_helper_param_name_true.ll	helpers	present	^witness-map point [^ ]+ func=main loc=49:5 .*params=([^ ]*,)?[^ ]*=i(,|$)
test/llvmfront/inputs/witness_helper_param_name_true.ll	helpers	absent	loc=71:3
# tailcallelim: the header tailrecurse stands before f's first statement and
# names both parameters
test/llvmfront/inputs/witness_tail_recursion_true.ll	witness	present	^witness-map point [^ ]+ func=f loc=- start=8:9 before=\[12:3\] params=([^ ]*=n,[^ ]*=acc|[^ ]*=acc,[^ ]*=n)$
# every function inlined into the threads: the store after the inlined call
# in y = f(); is in the middle of that statement, not after f's return x;
test/llvmfront/inputs/witness_thread_call_return_true.ll	witness	present	^witness-map site 0 [^ ]+ sloc=39:5 before=\[39:7\]$
test/llvmfront/inputs/witness_thread_call_return_true.ll	witness	absent	sloc=39:5 before=\[23:10\]
# two inlined copies of x = n * 2; in set: set(1)'s folds the product and
# starts with the store, set(k)'s starts with the multiplication, which must
# be listed (as no step) so that the statement gets no invariant from set(1)'s
# copy alone
test/llvmfront/inputs/witness_inlined_copies_differ_true.ll	witness	present	^witness-map site 0 [^ ]+ sloc=23:9 before=\[41:11\] nostep$
test/llvmfront/inputs/witness_inlined_copies_differ_true.ll	witness	present	^witness-map site 0 [^ ]+ sloc=23:5 before=\[39:3\]$
TABLE
}

rows=$(table | grep -v '^#' | awk -F'\t' -v p="$pattern" 'NF == 4 && $1 ~ p')

docker run -i --rm --cpus=2 --memory=4g --user "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$root":/w -w /w "$image" bash -c '
exe=$1
tmp=$(mktemp -d)
printf "{ \"witness\": true }\n" > "$tmp/witness.json"
printf "{ \"witness\": true, \"passes\": { \"inline_helpers\": true } }\n" > "$tmp/helpers.json"
total=0 bad=0
while IFS=$(printf "\t") read -r input config want regex; do
  case $config in witness | helpers) ;; *) echo "bad config: $config"; exit 2 ;; esac
  map="$tmp/$(basename "$input").$config.map"
  if [ ! -f "$map" ]; then
    script/solver_config_with.sh ./config/solver/printer.json \
      "\"frontend\": {\"llvmfront\": \"$tmp/$config.json\"}" > "$tmp/$config.solver.json" || exit 2
    LLVMFRONT_WITNESS_MAP=1 timeout 30 "$exe" -c "$tmp/$config.solver.json" -p llvmsafe \
      "$input" > /dev/null 2> "$tmp/err"
    rc=$?
    grep "^witness-map " "$tmp/err" > "$map"
    if [ ! -s "$map" ]; then echo "no map for $input ($config), rc=$rc:"; tail -3 "$tmp/err"; fi
  fi
  total=$((total + 1))
  if grep -Eq -- "$regex" "$map"; then found=present; else found=absent; fi
  if [ "$found" = "$want" ]; then mark=ok; else mark=WRONG; bad=$((bad + 1)); fi
  printf "%s\t%s\t%s\t%s\t%s\n" "$mark" "$input" "$config" "$want" "$regex"
done
echo "$total rows, $bad not as expected"
[ $bad -eq 0 ]
' check "$exe" <<< "$rows"
status=$?
echo DONE
exit $status
