#!/bin/bash
# migrate_benchmark_layout.sh [--apply] -- bring a checkout's untracked benchmark directories into the layout of
# 2026-11-09 (benchmarks/<format>/<property>/<source>/, others' repositories under benchmarks/upstream/).
#
# Merging the commits that moved the tracked files leaves behind, at their old paths, what git does not track: the
# corpora script/fetch_benchmarks.sh fetched or generated, and the working directories of submodules.  Without
# --apply this only prints what it would do.  With --apply it moves each fetched or generated directory whose old
# path exists and whose new path does not (a plain `mv`, nothing is deleted); a directory present at both paths is
# reported and left alone.  An absorbed submodule is renamed to its new path and its two links rewritten (with
# --apply; nothing is copied, so a large one does not fill the disk); one with its git directory inside gets the
# `mv` printed; one with local changes is only reported.  A parent directory the move leaves empty (benchmarks/sygus-comp19-inv,
# benchmarks/fp_svcomp, benchmarks/QFL/stochastic_horn) is removed.  The links of sygus-comp19-inv/compare are relative and keep their depth, so they
# stay valid where they already point into benchmarks/upstream/sygus-comp.  Exit 0, or 1 when a pair was left alone.
set -u
cd "$(dirname "$0")/.." || exit 2
APPLY=0; [ "${1:-}" = --apply ] && APPLY=1
B=benchmarks
PAIRS="
sprouta upstream/sprouta
hyhorn upstream/hyhorn
heim-thesis upstream/heim-thesis
sprout-generated upstream/sprout-generated
sprouta-generated upstream/sprouta-generated
hyhorn-pcsp upstream/hyhorn-pcsp
C/cav2018term C/termination/cav2018term
C/fse2022 C/termination/fse2022
C/anant-dynamite C/termination/anant-dynamite
C/cav2015ltl C/ltl/cav2015ltl
C/ltlverp C/ltl/ltlverp
LTS/term-comp_llvm2lts LTS/termination/term-comp_llvm2lts
LTS/fse2022_llvm2lts LTS/termination/fse2022_llvm2lts
LTS/cav2018term_llvm2lts LTS/termination/cav2018term_llvm2lts
LTS/tacas2014 LTS/termination/tacas2014
LTS/ltlverp LTS/ltl/ltlverp
OCaml/recheck OCaml/relational/recheck
QFL/takisaka-toplas21 QFL/bounds/takisaka-toplas21
QFL/takisaka-toplas21-src QFL/bounds/takisaka-toplas21-src
QFL/lazylexrsm QFL/termination/lazylexrsm
QFL/lazylexrsm-src QFL/termination/lazylexrsm-src
pGCL/sar-oopsla25 pGCL/bounds/sar-oopsla25
pGCL/sar-oopsla25-src pGCL/bounds/sar-oopsla25-src
pGCL/cegispro2-src pGCL/bounds/cegispro2-src
pGCL/caesar-src pGCL/bounds/caesar-src
pGCL/mrwth pGCL/bounds/mrwth
LTS/jacm2017 LTS/ctl/jacm2017
QFL/pric3-cav20 QFL/bounds/pric3-cav20
QFL/pric3-cav20-qhes QFL/bounds/pric3-cav20-qhes
QFL/qvbs-mdp QFL/bounds/qvbs-mdp
QFL/qvbs-mdp-qhes QFL/bounds/qvbs-mdp-qhes
QFL/stochastic_horn/wang21-src QFL/bounds/wang21-src
sygus-comp19-inv/compare SyGuS/sygus-comp19-xc-code2inv
fp_svcomp/smt SMT/fp-svcomp
fp_svcomp/chc CHC/fp-svcomp
"
left=0
while read -r old new; do
  [ -n "$old" ] || continue
  [ -e "$B/$old" ] || continue
  if [ -e "$B/$new" ]; then echo "BOTH (left alone): $B/$old and $B/$new"; left=1; continue; fi
  if [ $APPLY -eq 1 ]; then
    mkdir -p "$(dirname "$B/$new")" && mv "$B/$old" "$B/$new" && echo "moved $B/$old -> $B/$new" &&
      { rmdir "$(dirname "$B/$old")" 2>/dev/null && echo "removed the emptied $(dirname "$B/$old")"; true; }
  else echo "would move $B/$old -> $B/$new"; fi
done <<< "$PAIRS"
# Submodules: the name in .gitmodules is the path before the move.
git config -f .gitmodules --get-regexp '^submodule\..*\.path$' | sed -E 's/^submodule\.(.*)\.path (.*)$/\1 \2/' |
while read -r name path; do
  [ "$name" = "$path" ] && continue
  if [ -n "$(ls -A "$name" 2>/dev/null)" ] && [ -z "$(ls -A "$path" 2>/dev/null)" ]; then
    if [ -n "$(git -C "$name" status --porcelain 2>/dev/null)" ]; then
      echo "submodule $name is checked out at its old path WITH LOCAL CHANGES: keep them first, then move it as below"
    elif [ -d "$name/.git" ]; then
      # an embedded repository carries its own git directory, so it moves as it is
      echo "submodule $name (its git directory inside it): rmdir $path; mkdir -p $(dirname "$path") && mv $name $path"
    elif [ -d ".git/modules/$name" ]; then
      # An absorbed one points at .git/modules by a relative path that a move breaks.  It is renamed and both links are
      # rewritten (the worktree's .git file and the module's core.worktree), as `git mv` does; nothing is copied.
      # Deleting it and checking it out again, the earlier advice, writes the whole checkout anew: for sv-comp, 12 GB
      # with 3 GB free on the drive that holds the WSL image (2026-11-09), which would have filled it.
      if [ $APPLY -eq 1 ]; then
        rel() { python3 -I -c 'import os,sys; print(os.path.relpath(sys.argv[1], sys.argv[2]))' "$1" "$2"; }
        top=$(pwd); md="$top/.git/modules/$name"
        [ -d "$path" ] && rmdir "$path" 2>/dev/null
        mkdir -p "$(dirname "$path")" && mv "$name" "$path" &&
          echo "gitdir: $(rel "$md" "$top/$path")" > "$path/.git" &&
          git config -f "$md/config" core.worktree "$(rel "$top/$path" "$md")" &&
          echo "moved submodule $name -> $path ($(git -C "$path" rev-parse --short HEAD))"
      else echo "would move submodule $name -> $path (renamed, its two links rewritten)"; fi
    else
      echo "submodule $name has no .git/modules/$name and no git directory of its own: check it by hand"
    fi
  fi
done
exit $left
