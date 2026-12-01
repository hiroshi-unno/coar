#!/bin/bash
# test_check_published_history.sh -- fixtures for script/check_published_history.sh, both directions: a throw-away
# repository holding one file per case, each scanned alone with --files (so the release computation is not involved),
# one line per case and "pass=N fail=M" last.  Run from the repository root: bash script/test_check_published_history.sh
set -u
CHK=$(cd "$(dirname "$0")" && pwd)/check_published_history.sh
T=$(mktemp -d) || exit 2
trap 'rm -rf "$T"' EXIT
cd "$T" || exit 2
git init -q . && git config user.email t@t && git config user.name t
mkdir -p docs benchmarks/x script
printf '# A document\n' > docs/SOME_PLAN.md
git add -A && git commit -qm init
C=$(git rev-parse --short=10 HEAD)
# a file per case: NAME|PATH|CONTENT (printf %b: \t and \n)|WANT (0 passes, 1 refused)
cases=(
  "branch-in-readme|benchmarks/x/README.md|Regenerated on branch readmehist-1125.|1"
  "commit-in-readme|benchmarks/x/README.md|Built from $C.|1"
  "agent-in-comment|benchmarks/x/a.smt2|; relabelled by a-pubhist|1"
  "session-in-comment|benchmarks/x/b.smt2|; written in session trip-11240656|1"
  "phrase-github-main|benchmarks/x/README.md|Not on github main yet.|1"
  "phrase-not-tracked|benchmarks/x/README.md|This file is not tracked since the move.|1"
  "phrase-md5|script/gen.sh|# main.exe md5 0123abcd|1"
  "docs-path-in-script|script/gen.sh|# see docs/SOME_PLAN.md|1"
  "docname-in-readme|benchmarks/x/README.md|The plan is SOME_PLAN.md.|1"
  "finding-id-in-comment|benchmarks/x/c.smt2|; reproduces C217|1"
  "tsv-header|benchmarks/x/t.tsv|# made on branch foo-1101|1"
  "date-since-in-readme|benchmarks/x/README.md|Since 2026-11-10 the set also holds Vol.|1"
  "date-sentence-start|benchmarks/x/NOTES.md|Done. On 2026-11-10 the labels were redone.|1"
  "date-line-start|benchmarks/x/README.md|- 2026-11-11: flexray again.|1"
  "date-decision-of|script/README.md|(the decision of 2026-11-25)|1"
  "date-outside-fact|benchmarks/x/README.md|v2 of 2025-07-01, contributed on 2026-09-13, as of 2026-08-06.|0"
  "date-in-data-file|benchmarks/x/f.smt2|; Since 2026-11-10 noted|0"
  "hex-not-a-commit|benchmarks/x/README.md|Instance hash 0a1b2c3d4e5f6a7b.|0"
  "branch-shape-outside-comment|benchmarks/x/d.smt2|(declare-fun pack-1101 () Int)|0"
  "tsv-data-row|benchmarks/x/u.tsv|name\tvalue\nrow-1101\t1|0"
  "c-standard|benchmarks/x/e.c|// valid C11 and C99|0"
  "paper-section|benchmarks/x/README.md|As in the paper's § 3.2.|0"
  "plain-readme|benchmarks/x/README.md|What the instances are and how to regenerate them.|0"
)
pass=0; fail=0
for c in "${cases[@]}"; do
  IFS='|' read -r name path content want <<< "$c"
  git rm -rqf benchmarks script >/dev/null 2>&1; mkdir -p "$(dirname "$path")"
  printf '%b\n' "$content" > "$path"
  git add -A && git commit -qm "$name"
  bash "$CHK" --limits /dev/null --files "$path" > out.txt 2>&1; got=$?
  if [ "$got" -eq "$want" ]; then pass=$((pass+1)); echo "ok   $name (exit $got)"
  else fail=$((fail+1)); echo "FAIL $name: exit $got, wanted $want"; sed 's/^/     /' out.txt; fi
done
# the ratchet: a limit covers a file's existing lines, a new line goes over it, a cleaned file is under it until lowered
git rm -rqf benchmarks script >/dev/null 2>&1; mkdir -p benchmarks/x
printf 'Made on branch foo-1101.\nWhat it is.\n' > benchmarks/x/README.md; git add -A && git commit -qm r1
printf '# header\n1\tbenchmarks/x/README.md\n' > lim.txt
ratchet() {  # NAME WANT
  bash "$CHK" --limits lim.txt --files benchmarks/x/README.md > out.txt 2>&1; got=$?
  if [ "$got" -eq "$2" ]; then pass=$((pass+1)); echo "ok   $1 (exit $got)"
  else fail=$((fail+1)); echo "FAIL $1: exit $got, wanted $2"; sed 's/^/     /' out.txt; fi
}
ratchet ratchet-covered 0
printf 'Made on branch foo-1101.\nAnd on bar-1102.\n' > benchmarks/x/README.md; git commit -qam r2
ratchet ratchet-new-line-over 1
printf 'What it is.\n' > benchmarks/x/README.md; git commit -qam r3
ratchet ratchet-under-until-lowered 1
bash "$CHK" --limits lim.txt --update-limits --files benchmarks/x/README.md > /dev/null 2>&1
if [ "$(grep -vc '^#' lim.txt)" = 0 ] && grep -q '^# header' lim.txt; then pass=$((pass+1)); echo "ok   update-limits-lowers"
else fail=$((fail+1)); echo "FAIL update-limits-lowers:"; sed 's/^/     /' lim.txt; fi
ratchet ratchet-after-lowering 0
echo "pass=$pass fail=$fail"
[ "$fail" -eq 0 ]
