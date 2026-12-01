#!/bin/bash
# test_ab_tally.sh -- fixtures for script/measure/ab_tally.py: one row pair per class (WRONG on either arm, DISAGREE,
# LOST, GAIN, SLOWER, FASTER, same, MISSING), the SLOWER rule's two thresholds each on both sides of its boundary, the
# three layouts, an --expect table, YES/NO of a termination problem, a duplicate row refused and kept, an unreadable
# verdict cell, and the exit statuses.  No solver runs.  Prints one line per case and "pass=N fail=M" last.
# Run from anywhere: bash script/test_ab_tally.sh
set -u
TALLY=$(cd "$(dirname "$0")" && pwd)/measure/ab_tally.py
T=$(mktemp -d) || exit 2
trap 'rm -rf "$T"' EXIT
pass=0; fail=0
ok() { pass=$((pass+1)); echo "ok   $1"; }
bad() { fail=$((fail+1)); echo "FAIL $1"; sed 's/^/     /' "$T/out"; }
# expect_line NAME CLASS FILE [SIDE]: the tally printed FILE under CLASS (and the WRONG side when given)
expect_line() {
  if awk -F'\t' -v k="$2" -v f="$3" -v s="${4:-}" '$1==k && $2==f && (s=="" || $NF==s) { x=1 } END { exit !x }' "$T/out"
  then ok "$1"; else bad "$1: no $2 line for $3 ${4:-}"; fi
}
expect_no_class() {  # NAME FILE: FILE is in no printed class (it is same)
  if awk -F'\t' -v f="$2" '$2==f { x=1 } END { exit x }' "$T/out"; then ok "$1"; else bad "$1: $2 printed"; fi
}
expect_rc() { if [ "$2" -eq "$3" ]; then ok "$1 (exit $2)"; else bad "$1: exit $2, wanted $3"; fi; }
expect_grep() { if grep -q -- "$2" "$T/out"; then ok "$1"; else bad "$1: no '$2'"; fi; }

# jobq layout: file config rc verdict time host
row() { printf '%s\tcfg.json\t0\t%s\t%s\th\n' "$1" "$2" "$3"; }
{
  row b/wc_valid.qhes valid 1;            row b/wb_valid.qhes invalid 1
  row b/dis.qhes valid 1;                 row b/lost.qhes 'valid, 0.1s, bound 1' 3
  row b/gain.qhes '(none)' 120;           row b/slow_in.qhes valid 10
  row b/slow_at_ratio.qhes valid 10;      row b/slow_at_add.qhes valid 1
  row b/slow_past_add.qhes valid 1;       row b/fast_in.qhes valid 20.1
  row b/fast_at_ratio.qhes valid 20;      row b/same_dec.qhes invalid 4
  row b/same_none.qhes unknown 120;       row b/only_base.qhes valid 1
  row b/notime.qhes valid -
} > "$T/base.tsv"
{
  row b/wc_valid.qhes invalid 1;          row b/wb_valid.qhes valid 1
  row b/dis.qhes invalid 1;               row b/lost.qhes timeout 120
  row b/gain.qhes 'valid@0.2' 0.2;        row b/slow_in.qhes valid 20.1
  row b/slow_at_ratio.qhes valid 20;      row b/slow_at_add.qhes valid 6
  row b/slow_past_add.qhes valid 6.1;     row b/fast_in.qhes valid 10
  row b/fast_at_ratio.qhes valid 10;      row b/same_dec.qhes invalid 5
  row b/same_none.qhes '(none)' 120;      row b/only_cand.qhes valid 1
  row b/notime.qhes valid 100
} > "$T/cand.tsv"
python3 -I "$TALLY" --layout jobq --base-rows "$T/base.tsv" --cand-rows "$T/cand.tsv" > "$T/out" 2>&1; rc=$?
expect_rc "jobq: a WRONG file exits 1" $rc 1
expect_line "WRONG on the candidate" WRONG b/wc_valid.qhes cand
expect_line "WRONG on the base" WRONG b/wb_valid.qhes base
expect_line "DISAGREE with no known verdict" DISAGREE b/dis.qhes
expect_line "LOST (verdict cell with details)" LOST b/lost.qhes
expect_line "GAIN (verdict cell with @SECS)" GAIN b/gain.qhes
expect_line "SLOWER past both thresholds (10 -> 20.1)" SLOWER b/slow_in.qhes
expect_no_class "not SLOWER at exactly the ratio (10 -> 20)" b/slow_at_ratio.qhes
expect_no_class "not SLOWER at exactly base + 5 s though past 2x (1 -> 6)" b/slow_at_add.qhes
expect_line "SLOWER just past base + 5 s (1 -> 6.1)" SLOWER b/slow_past_add.qhes
expect_line "FASTER past both thresholds (20.1 -> 10)" FASTER b/fast_in.qhes
expect_no_class "not FASTER at exactly the ratio (20 -> 10)" b/fast_at_ratio.qhes
expect_no_class "same: same verdict, close walls" b/same_dec.qhes
expect_no_class "same: neither decided (unknown vs (none))" b/same_none.qhes
expect_no_class "no SLOWER without a base time" b/notime.qhes
expect_line "MISSING base-only" MISSING b/only_base.qhes base-only
expect_line "MISSING cand-only" MISSING b/only_cand.qhes cand-only
expect_grep "totals and DONE line" 'DONE ab_tally compared=14 wrong=2 disagree=1 lost=1 gain=1 slower=2 faster=1 same=6 missing=2'
expect_grep "wrong rows per arm" 'wrong rows base 1 cand 1'

# --all prints the same files; an arm with no wrong file exits 0
python3 -I "$TALLY" --layout jobq --all --base-rows "$T/base.tsv" --cand-rows "$T/base.tsv" > "$T/out" 2>&1; rc=$?
expect_rc "an arm against itself: WRONG base on both sides exits 1" $rc 1
expect_line "--all prints same lines" same b/same_dec.qhes
grep -v -e wb_valid -e dis.qhes "$T/base.tsv" > "$T/clean.tsv"
python3 -I "$TALLY" --layout jobq --base-rows "$T/clean.tsv" --cand-rows "$T/clean.tsv" > "$T/out" 2>&1; rc=$?
expect_rc "no WRONG or DISAGREE exits 0" $rc 0

# unreadable verdict cell, duplicates
{ cat "$T/base.tsv"; row b/broken.qhes 0 1; } > "$T/broken.tsv"
python3 -I "$TALLY" --layout jobq --base-rows "$T/broken.tsv" --cand-rows "$T/cand.tsv" > "$T/out" 2>&1; rc=$?
expect_rc "a non-verdict in the verdict column exits 3" $rc 3
expect_grep "it names the cell" '"0" is not a verdict'
{ cat "$T/clean.tsv"; row b/lost.qhes '(none)' 120; } > "$T/dup.tsv"
python3 -I "$TALLY" --layout jobq --base-rows "$T/dup.tsv" --cand-rows "$T/cand.tsv" > "$T/out" 2>&1; rc=$?
expect_rc "two rows of one file on one arm are refused" $rc 3
python3 -I "$TALLY" --layout jobq --dup last --base-rows "$T/dup.tsv" --cand-rows "$T/cand.tsv" > "$T/out" 2>&1
expect_no_class "--dup last keeps the later row (not LOST)" b/lost.qhes
python3 -I "$TALLY" --layout jobq --dup first --base-rows "$T/dup.tsv" --cand-rows "$T/cand.tsv" > "$T/out" 2>&1
expect_line "--dup first keeps the earlier row (LOST)" LOST b/lost.qhes

# clA layout, both arms in one table: file arm run rc time verdict host
printf 'x/a_unsat.smt2\tB\t1\t0\t2\tunsat\th\nx/a_unsat.smt2\tC\t1\t124\t300\ttimeout\th\nx/c_sat.smt2\tB\t1\t0\t1\tsat\th\nx/c_sat.smt2\tC\t1\t0\t1\tunsat\th\n' > "$T/cla.tsv"
python3 -I "$TALLY" "$T/cla.tsv" --base-label B --cand-label C > "$T/out" 2>&1
expect_line "clA: LOST" LOST x/a_unsat.smt2
expect_line "clA: WRONG on the candidate" WRONG x/c_sat.smt2 cand
python3 -I "$TALLY" "$T/cla.tsv" > "$T/out" 2>&1; rc=$?
expect_rc "one table without arm labels is a usage error" $rc 2

# pqe layout: prob file arm run rc wall verdict ... host
printf 'qfl\tq/g.qhes\tB0\t1\t0\t120\tunknown\th\nqfl\tq/g.qhes\tS\t1\t0\t1\tinvalid\th\n' > "$T/pqe.tsv"
python3 -I "$TALLY" --layout pqe "$T/pqe.tsv" --base-label B0 --cand-label S > "$T/out" 2>&1
expect_line "pqe: GAIN" GAIN q/g.qhes
# --expect overrides a missing suffix
printf 'q/g.qhes\tvalid\n' > "$T/exp.tsv"
python3 -I "$TALLY" --layout pqe "$T/pqe.tsv" --base-label B0 --cand-label S --expect "$T/exp.tsv" > "$T/out" 2>&1
expect_line "--expect: WRONG against the table" WRONG q/g.qhes cand

# YES/NO of a termination problem
printf 't/l_true-termination.t2\tB\t1\t0\t1\tYES\th\nt/l_true-termination.t2\tC\t1\t0\t1\tNO\th\n' > "$T/term.tsv"
python3 -I "$TALLY" "$T/term.tsv" --base-label B --cand-label C --problem ltsterm > "$T/out" 2>&1
expect_line "ltsterm: NO on a terminating name is WRONG" WRONG t/l_true-termination.t2 cand
python3 -I "$TALLY" "$T/term.tsv" --base-label B --cand-label C > "$T/out" 2>&1
expect_line "without --problem, YES against NO is DISAGREE" DISAGREE t/l_true-termination.t2

echo "pass=$pass fail=$fail"
[ "$fail" -eq 0 ]
