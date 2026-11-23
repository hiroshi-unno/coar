#!/bin/bash
# Write the higher-order recursion scheme of every HOSAT problem of benchmarks/HOSAT/AAAI2025 (the instances of Unno,
# Tsukada and Jiang, Solving Higher-Order Quantified Boolean Satisfiability via Higher-Order Model Checking, AAAI 2025)
# as HOMCSat's reduction gives it: a recursion scheme with an alternating tree automaton (%BEGING, %BEGINR, %BEGINATA),
# whose acceptance is the problem's satisfiability.
#
#   script/gen_hors_aaai2025.sh [OUT]   generate into OUT (default benchmarks/HORS/AAAI2025, which is ignored);
#                                       script/fetch_benchmarks.sh hors-aaai2025 runs this
#
# Needs main.exe built (BIN, default ./_build/default/main.exe); run from the repository root.  Each problem is
#   main.exe -c ./config/solver/printer.json -p hosat benchmarks/HOSAT/AAAI2025/<name>.hosat > OUT/<name>.hrs
# and OUT/MANIFEST.tsv records the CoAR commit and, per problem, the sha256 of source and output.  Every output is
# compared with script/fetch/hors-aaai2025.pinned (source path <TAB> sha256 of the output); a difference, a missing or
# an extra output is listed and the script exits with status 3 (the files are still placed).  PIN_WRITE=FILE writes a
# pin from this run instead; a new pin is a decision, taken when the reduction changes on purpose.
set -u
export LC_ALL=C
OUT=${1:-benchmarks/HORS/AAAI2025}
BIN=${BIN:-./_build/default/main.exe}
SRC=benchmarks/HOSAT/AAAI2025
PINNED=${PINNED:-script/fetch/hors-aaai2025.pinned}
die() { echo "gen_hors_aaai2025: $*" >&2; exit 1; }
[ -x "$BIN" ] || die "no $BIN (build main.exe first)"
[ -d "$SRC" ] || die "no $SRC (run from the repository root)"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
mkdir -p "$OUT" || exit 1
body=$(mktemp) || exit 1; trap 'rm -f "$body"' EXIT
for f in "$SRC"/*.hosat; do
  n=$(basename "$f" .hosat)
  "$BIN" -c ./config/solver/printer.json -p hosat "$f" > "$OUT/$n.hrs" 2> "$OUT/$n.err"
  rc=$?
  [ $rc -eq 0 ] && [ -s "$OUT/$n.hrs" ] || die "$f: exit status $rc ($(head -c 200 "$OUT/$n.err"))"
  rm -f "$OUT/$n.err"
  printf '%s\t%s\t%s\n' "$f" "$(sha256sum < "$f" | cut -d' ' -f1)" "$(sha256sum < "$OUT/$n.hrs" | cut -d' ' -f1)" >> "$body"
done
{ echo "# HOSAT/AAAI2025 as recursion schemes, HOMCSat's reduction (script/gen_hors_aaai2025.sh)"
  echo "# date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# coar commit: $(git rev-parse HEAD 2>/dev/null || echo unknown); main.exe md5 $(md5sum < "$BIN" | cut -d' ' -f1)"
  echo "# command: main.exe -c ./config/solver/printer.json -p hosat <source>"
  echo "# source_path	sha256_source	sha256_output"
  cat "$body"; } > "$OUT/MANIFEST.tsv"
echo "$OUT: $(wc -l < "$body") recursion schemes written"
if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# outputs of script/gen_hors_aaai2025.sh, pinned: source_path<TAB>sha256 of the output"
    echo "# from CoAR $(git rev-parse HEAD 2>/dev/null)"
    cut -f1,3 "$body"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($(wc -l < "$body") outputs)"
fi
if [ -f "$PINNED" ]; then
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 <(grep -v '^#' "$PINNED" | sort) <(cut -f1,3 "$body" | sort) | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $PINNED ($(printf '%s\n' "$diffs" | wc -l) files; pinned, this run):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "every output matches the pin $PINNED"
else
  echo "no pin at $PINNED: outputs not compared"
fi
