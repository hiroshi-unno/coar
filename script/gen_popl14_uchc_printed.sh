#!/bin/bash
# Write the UCHC form of each muCLP file of benchmarks/muCLP/popl2014_games (the games of Beyene, Chaudhuri, Popeea
# and Rybalchenko, A constraint-based approach to solving games on infinite graphs, POPL 2014,
# https://doi.org/10.1145/2535838.2535860, Table 1, written here as muCLP and tracked), as main.exe's Printer prints
# it under muclp_format UCHC (lib/muCLP/toChc.ml): a greatest-fixpoint (safety) query through its dual, a
# least-fixpoint (reachability) query directly, so that the muCLP file is the single source of this form.
#
#   script/gen_popl14_uchc_printed.sh [OUT]   generate into OUT (default benchmarks/UCHC/popl2014_games_from_muclp,
#                                             which is ignored); script/fetch_benchmarks.sh popl2014-games-uchc-printed
#                                             runs this and checks OUT against script/fetch/popl2014-games-uchc-printed.manifest
#
# Needs main.exe built (BIN, default ./_build/default/main.exe, else ./main.exe); run from the repository root.
# Each output is OUT/<stem>_<label>.smt2 for a source <stem>_<valid|invalid>.hes: three comment lines naming the paper
# and the source, the line "; expected: <label>", then exactly what
#   main.exe -c <printer config: ["Printer",{"muclp_format":["UCHC"]}]> -p muclp <source>
# writes to stdout.  The printer's first line says which verdict of the query `sat` stands for ("satisfiable iff the
# query is valid" or "... invalid"); the label is `sat` when that verdict is the source's and `unsat` otherwise.
# A query mixing least and greatest fixpoints has no UCHC form and the printer refuses it (the Buchi and parity games):
# such a source is reported as refused and written nowhere.  Any other failure stops the script (exit 1).
set -u
export LC_ALL=C
OUT=${1:-benchmarks/UCHC/popl2014_games_from_muclp}
BIN=${BIN:-./_build/default/main.exe}
[ -x "$BIN" ] || BIN=./main.exe
SRC=benchmarks/muCLP/popl2014_games
die() { echo "gen_popl14_uchc_printed: $*" >&2; exit 1; }
[ -x "$BIN" ] || die "no main.exe (build it first)"
[ -d "$SRC" ] || die "no $SRC (run from the repository root)"
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
mkdir -p "$OUT" || exit 1
tmp=$(mktemp -d) || exit 1; trap 'rm -rf "$tmp"' EXIT
printf '["Printer",{"muclp_format":["UCHC"]}]\n' > "$tmp/printer.json"
written=0; refused=0
for f in "$SRC"/*.hes; do
  base=$(basename "$f" .hes); stem=${base%_*}; verdict=${base##*_}
  case $verdict in valid|invalid) ;; *) die "$f: the name does not end in _valid or _invalid" ;; esac
  "$BIN" -c "$tmp/printer.json" -p muclp "$f" > "$tmp/out" 2> "$tmp/err"
  rc=$?
  first=$(head -n 1 "$tmp/out")
  if [ $rc -ne 0 ] || [ "${first#; UCHC form}" = "$first" ]; then
    # the printer's refusal of a mixed-fixpoint query names the missing form; anything else is a failure
    if grep -q -e 'form of this muCLP' -e 'refus' "$tmp/err"; then
      echo "refused: $f ($(tail -n 1 "$tmp/err" | head -c 200))"; refused=$((refused + 1)); continue
    fi
    die "$f: exit status $rc ($(tail -n 1 "$tmp/err" | head -c 200))"
  fi
  case $first in
    *'iff the query is valid'*) sat_verdict=valid ;;
    *'iff the query is invalid'*) sat_verdict=invalid ;;
    *) die "$f: the printer's first line names no verdict: $first" ;;
  esac
  if [ "$verdict" = "$sat_verdict" ]; then label=sat; else label=unsat; fi
  { echo '; Beyene, Chaudhuri, Popeea, Rybalchenko, "A constraint-based approach to solving games on infinite graphs", POPL 2014,'
    echo "; https://doi.org/10.1145/2535838.2535860: the game of $f (whose header"
    echo "; says which game and how it is read), printed by main.exe's Printer with muclp_format UCHC (lib/muCLP/toChc.ml)."
    echo "; expected: $label"
    cat "$tmp/out"; } > "$OUT/${stem}_$label.smt2"
  written=$((written + 1))
done
echo "$OUT: $written UCHC files written, $refused sources refused by the printer"
