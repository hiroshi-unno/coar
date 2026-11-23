#!/bin/bash
# Programs that create threads, through the whole route: this ptr2arr
# (ILP32, --scalar-cells, clang preprocessing, as Athena runs it for
# unreach-call), clang 19 with Athena's flags at -m32, then a CoAR main.exe
# with the direct LLVM translation (-p llvmsafe), without and with the
# reduction setting; the answer is compared with the verdict the file's name
# ends with (_true: YES, _false: NO).  An input whose first line says
# "p2a-mode: memory-safety" is rewritten with the memory-safety checks
# (violations reach reach_error; valid-memtrack unchecked), one whose first
# line says "p2a-mode: memtrack" with valid-memtrack checked too, also where
# executions do not end (--memtrack-nonterminating).  The inputs are tests/threads/*.c and
# the pthread inputs of tests/cases named _true or _false.  With STRIP=1 the
# atomic regions the rewriting places (every call of
# __VERIFIER_atomic_begin/end in the output; the inputs here call none) are
# deleted before compiling: each input of tests/threads/ whose answer then
# changes catches a missing region.  A wrong answer fails; MAYBE or a timeout
# is counted unanswered.  One run at a time.  ONLY=prefix runs only the
# inputs of tests/threads/ whose names start with it (and tests/cases' too).
#
#   tests/threads.sh MAIN_EXE OUTDIR [timeout_s]
set -u
tdir=$(cd "$(dirname "$0")" && pwd)
here=$(cd "$tdir/../../lib/Ptr2ArrFC" && pwd)
repo=$(cd "$here/../.." && pwd)
exe="$here/_build/default/bin/ptr2arr.exe"
main=$(realpath "$1"); out=$2; T=${3:-30}
mkdir -p "$out" || exit 2
out=$(cd "$out" && pwd)
right=0; wrong=0; unanswered=0
for src in "$tdir"/threads/${ONLY:-}*.c "$tdir"/cases/c2*_pthread_*_true.c "$tdir"/cases/c2*_pthread_*_false.c; do
  [ -f "$src" ] || continue
  b=$(basename "$src" .c)
  case "$b" in *_true) want=YES ;; *_false) want=NO ;; *) continue ;; esac
  d="$out/$b"; mkdir -p "$d"
  # an input whose first line says "p2a-mode: memory-safety" is rewritten
  # with the memory-safety checks (every violation a call of reach_error,
  # valid-memtrack not checked), so that _true says no violation is reachable
  # "p2a-mode: memtrack" adds valid-memtrack, checked where executions end
  # and where they may not (as the SV-COMP wrapper asks for it)
  mode=(); head -1 "$src" | grep -q 'p2a-mode: memory-safety' && mode=(--memory-safety --violation-markers=reach-error --memtrack-check=none)
  head -1 "$src" | grep -q 'p2a-mode: memtrack' && mode=(--memory-safety --violation-markers=reach-error --memtrack-nonterminating)
  if ! (cd "$d" && "$exe" --data-model=ILP32 --scalar-cells --clang=clang-19 "${mode[@]}" -o p2a.c --record=p2a.json "$src" > p2a.log 2>&1); then
    echo "unanswered $b (rewriting refused or failed: $(grep -m1 -o 'unsupported: .*' "$d/p2a.log"))"; unanswered=$((unanswered + 2)); continue
  fi
  [ "${STRIP:-0}" = 1 ] && sed -i '/^ *__VERIFIER_atomic_\(begin\|end\)();$/d' "$d/p2a.c"
  if ! clang-19 -S -emit-llvm -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off \
       -fsanitize=shift-base -fsanitize-trap=shift-base -Wno-error=int-conversion \
       -Wno-error=implicit-function-declaration -Wno-error=implicit-int \
       -Wno-error=incompatible-function-pointer-types -g -m32 "$d/p2a.c" -o "$d/p2a.ll" 2> "$d/clang.log"; then
    echo "WRONG $b: clang failed on the rewritten program"; wrong=$((wrong + 2)); continue
  fi
  for cfg in plain reduction; do
    lc=()
    if [ $cfg = reduction ]; then
      # the reduction setting is the LLVM frontend configuration the solver configuration names
      (cd "$repo" && script/solver_config_with.sh ./config/solver/muval.json \
         '"frontend": {"llvmfront": "./config/llvmfront/reduction.json"}' > "$d/reduction.solver.json") || exit 2
      lc=(-c "$d/reduction.solver.json")
    fi
    (cd "$repo" && timeout -s TERM "$T" "$main" "${lc[@]}" -p llvmsafe "$d/p2a.ll" > "$d/$cfg.out" 2> "$d/$cfg.err"); rc=$?
    got=$(head -1 "$d/$cfg.out"); [ $rc -eq 124 ] && got=timeout
    if [ "$got" = "$want" ]; then right=$((right + 1))
    elif [ "$got" = MAYBE ] || [ "$got" = timeout ]; then
      unanswered=$((unanswered + 1)); echo "unanswered $b $cfg ($got) $(grep -m1 -o 'unknown: .*' "$d/$cfg.err")"
    else wrong=$((wrong + 1)); echo "WRONG $b $cfg: expected $want, got '$got' (exit $rc)"; fi
  done
done
echo "$right right, $unanswered unanswered, $wrong wrong"
echo DONE
[ $wrong -eq 0 ]
