#!/usr/bin/env bash
# Print a sample of the generated probabilised LTL-VerP files (benchmarks/QFL/omega_regular/ltlverp_prob, made by
# script/gen_ltlverp_prob.sh) in which no program appears twice.
#
#   script/sample_ltlverp_prob.sh [per_cell] [seed]      (from the repository root; defaults 3 and 1)
#
# The set has eight cells (properties RA OV RC PR x variants loop assign), each holding the same programs.
# A rule applied to each cell's list by position (every k-th file, the first n) therefore picks the same
# programs in every cell, so a "24-file sample" covers three programs.  Here the programs are shuffled once
# with the seed and dealt out to the cells in turn, so per_cell x 8 files name per_cell x 8 distinct programs
# (fewer only if a cell lacks the program dealt to it, which is reported on stderr).
# Output: one path per line, then a last line "SAMPLED <n> files, <m> distinct programs".
set -u
cd "$(dirname "$0")/.." || exit 2
PER=${1:-3}
SEED=${2:-1}
DIR=benchmarks/QFL/omega_regular/ltlverp_prob
[ -d "$DIR/RA" ] || { echo "no $DIR: run script/gen_ltlverp_prob.sh first" >&2; exit 2; }
CELLS=()
for s in RA OV RC PR; do for v in loop assign; do CELLS+=("$s $v"); done; done
mapfile -t PROGS < <(ls "$DIR/RA" | sed -n 's/\.loop\.qhes$//p' | sort \
  | awk -v seed="$SEED" 'BEGIN{srand(seed)} {print rand() "\t" $0}' | sort -k1,1 | cut -f2)
need=$(( PER * ${#CELLS[@]} ))
[ "${#PROGS[@]}" -ge "$need" ] || { echo "only ${#PROGS[@]} programs for $need picks" >&2; exit 2; }
n=0; i=0; declare -A seen
for ((k = 0; k < PER; k++)); do
  for c in "${CELLS[@]}"; do
    set -- $c
    p=${PROGS[$i]}; i=$((i + 1))
    f="$DIR/$1/$p.$2.qhes"
    if [ -f "$f" ]; then echo "$f"; n=$((n + 1)); seen[$p]=1
    else echo "missing: $f" >&2; fi
  done
done
echo "SAMPLED $n files, ${#seen[@]} distinct programs"
