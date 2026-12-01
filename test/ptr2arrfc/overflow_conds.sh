#!/bin/bash
# The check functions of ptr2arr --check-overflow tested against a reference
# (tests/overflow_conds.c), and the choice functions of
# --wrap-integers=arbitrary against another (tests/overflow_choices.c), in
# both data models.
# usage: tests/overflow_conds.sh WORKDIR ; ends with one "MODEL ok|FAIL" line
# per data model and one "MODEL arbitrary ok|FAIL" line, and DONE.
set -u
tdir=$(cd "$(dirname "$0")" && pwd)
here=$(cd "$tdir/../../lib/Ptr2ArrFC" && pwd)
exe="$here/_build/default/bin/ptr2arr.exe"
work=${1:?usage: overflow_conds.sh WORKDIR}
mkdir -p "$work"
for model in LP64 ILP32; do
  m=; [ "$model" = ILP32 ] && m=-m32
  "$exe" --check-overflow --data-model=$model -o "$work/out_$model.c" \
    "$tdir/overflow_conds_ops.c" > "$work/transform_$model.log" 2>&1 \
    || { echo "$model transform-fail"; continue; }
  gcc -O0 -w $m -Dmain=p2a_unused_main -c "$work/out_$model.c" -o "$work/out_$model.o" \
    && gcc -O0 -w $m "$tdir/overflow_conds.c" "$work/out_$model.o" -o "$work/conds_$model" \
    || { echo "$model compile-fail"; continue; }
  if "$work/conds_$model" > "$work/conds_$model.log" 2>&1; then echo "$model ok"
  else echo "$model FAIL"; fi
  cat "$work/conds_$model.log"
done
for model in LP64 ILP32; do
  m=; [ "$model" = ILP32 ] && m=-m32
  "$exe" --wrap-integers=arbitrary --data-model=$model -o "$work/arb_$model.c" \
    "$tdir/overflow_conds_ops.c" > "$work/transform_arb_$model.log" 2>&1 \
    || { echo "$model arbitrary transform-fail"; continue; }
  gcc -O0 -w $m -Dmain=p2a_unused_main -c "$work/arb_$model.c" -o "$work/arb_$model.o" \
    && gcc -O0 -w $m "$tdir/overflow_choices.c" "$work/arb_$model.o" -o "$work/choices_$model" \
    || { echo "$model arbitrary compile-fail"; continue; }
  if "$work/choices_$model" > "$work/choices_$model.log" 2>&1; then echo "$model arbitrary ok"
  else echo "$model arbitrary FAIL"; fi
  cat "$work/choices_$model.log"
done
echo DONE
