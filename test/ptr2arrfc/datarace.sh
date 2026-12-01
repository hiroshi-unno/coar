#!/bin/bash
# The data-race check through the whole route: this ptr2arr with
# --check-data-race (ILP32, --scalar-cells, clang preprocessing), clang 19
# with Athena's flags at -m32, then a CoAR main.exe with the direct LLVM
# translation (-p llvmsafe), without and with the reduction setting.  The
# answer is compared with the no-data-race verdict the file's name ends with
# (_true: YES, no race; _false: NO, a race).  The inputs are
# tests/datarace/*.c.  With STRIP=1 the checks the rewriting places (every
# call of reach_error in the output) are deleted before compiling: each _false
# input whose answer then stays NO would show the race found some other way.
# A wrong answer fails; MAYBE or a timeout is counted unanswered.  One run at
# a time.  DATA_MODEL=LP64 runs the same route for 64-bit (ptr2arr's
# --data-model=LP64, clang -m64), for a host without 32-bit C headers, where
# every ILP32 rewriting fails and the run answers nothing.
#
#   tests/datarace.sh MAIN_EXE OUTDIR [timeout_s]
set -u
tdir=$(cd "$(dirname "$0")" && pwd)
here=$(cd "$tdir/../../lib/Ptr2ArrFC" && pwd)
repo=$(cd "$here/../.." && pwd)
exe="$here/_build/default/bin/ptr2arr.exe"
main=$(realpath "$1"); out=$2; T=${3:-30}
dm=${DATA_MODEL:-ILP32}
case "$dm" in ILP32) mflag=-m32 ;; LP64) mflag=-m64 ;; *) echo "DATA_MODEL must be ILP32 or LP64" >&2; exit 2 ;; esac
mkdir -p "$out" || exit 2
out=$(cd "$out" && pwd)
right=0; wrong=0; unanswered=0
for src in "$tdir"/datarace/*.c; do
  b=$(basename "$src" .c)
  case "$b" in *_true) want=YES ;; *_false) want=NO ;; *) continue ;; esac
  d="$out/$b"; mkdir -p "$d"
  if ! (cd "$d" && "$exe" --data-model="$dm" --scalar-cells --clang=clang-19 --check-data-race \
         -o p2a.c --record=p2a.json "$src" > p2a.log 2>&1); then
    echo "unanswered $b (rewriting refused or failed: $(grep -m1 -o 'unsupported: .*' "$d/p2a.log"))"; unanswered=$((unanswered + 2)); continue
  fi
  [ "${STRIP:-0}" = 1 ] && sed -i 's/reach_error();/;/' "$d/p2a.c"
  if ! clang-19 -S -emit-llvm -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off \
       -fsanitize=shift-base -fsanitize-trap=shift-base -Wno-error=int-conversion \
       -Wno-error=implicit-function-declaration -Wno-error=implicit-int \
       -Wno-error=incompatible-function-pointer-types -g "$mflag" "$d/p2a.c" -o "$d/p2a.ll" 2> "$d/clang.log"; then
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
    # ${lc[@]+...}: bash before 4.4 reads an empty array as unbound under set -u
    (cd "$repo" && timeout -s TERM "$T" "$main" ${lc[@]+"${lc[@]}"} -p llvmsafe "$d/p2a.ll" > "$d/$cfg.out" 2> "$d/$cfg.err"); rc=$?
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
