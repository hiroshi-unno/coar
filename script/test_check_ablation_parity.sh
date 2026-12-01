#!/bin/bash
# test_check_ablation_parity.sh -- fixture test of the README half of script/check_ablation_parity.sh, both directions.
# The tree's config/solver/ablation/README.md passes; a copy whose PLDI 2027 row has an empty "what is off" cell, a copy
# whose first table has an empty "removes" cell, and one whose "used by" cell is a bare dash are each refused
# (EMPTY-CELL, exit 1) naming the arm and the column.  Needs no reader (--readme-only).
# Run from the repository root.  Prints one line per failing case and "test_check_ablation_parity: N passed, M failed".
cd "$(dirname "$0")/.." || exit 2
S=${1:-script/check_ablation_parity.sh}
R=config/solver/ablation/README.md
T=$(mktemp -d) || exit 2; trap 'rm -rf "$T"' EXIT
pass=0; fail=0
run() { # NAME README EXPECT_RC GREP
  out=$(bash "$S" --readme-only --readme "$2" 2>&1); rc=$?
  if [ "$rc" = "$3" ] && { [ -z "$4" ] || grep -q -- "$4" <<< "$out"; }; then pass=$((pass+1))
  else fail=$((fail+1)); echo "FAIL $1: expected rc $3 ${4:+and '$4'}, got rc $rc: $(head -3 <<< "$out")"; fi; }
run tree_readme "$R" 0 ''
# the "what is off" cell (third) of the first PLDI 2027 row emptied
awk -F'|' 'BEGIN{OFS="|"} !done && /what is off/ {t=1} t && !done && $2 ~ /`mucyc_/ {$4=" "; done=1} {print}' "$R" > "$T/off.md"
run empty_what_is_off "$T/off.md" 1 'EMPTY-CELL mucyc_.*"what is off"'
# the "removes" cell of the first table's first arm emptied
awk -F'|' 'BEGIN{OFS="|"} !done && $2 ~ /`muval_ppm_popl27_no_scc`/ {$4=" "; done=1} {print}' "$R" > "$T/rm.md"
run empty_removes "$T/rm.md" 1 'EMPTY-CELL muval_ppm_popl27_no_scc: the "removes"'
# the "used by" cell (last) a bare dash
awk -F'|' 'BEGIN{OFS="|"} !done && $2 ~ /`muval_no_optimizer`/ {$(NF-1)=" - "; done=1} {print}' "$R" > "$T/use.md"
run dash_used_by "$T/use.md" 1 'EMPTY-CELL muval_no_optimizer: the "used by"'
echo "test_check_ablation_parity: $pass passed, $fail failed"
[ $fail -eq 0 ]
