#!/bin/bash
# The UCHC form of the infinite-state reactive-synthesis games, from their muCLP encodings.
#
#   script/gen_issy_uchc.sh [-b BIN] [-e EXPECTED] IN_DIR OUT_DIR [NAME ...]
#   (IN_DIR is usually benchmarks/muCLP/issy, OUT_DIR benchmarks/UCHC/issy, both ignored by git)
#
# IN_DIR holds the `.hes` files script/gen_issy_hes.py writes; each named game
# (default: every `.hes` there) is printed by main.exe's Printer with `muclp_format = UCHC` (MuCLP.ToChc: a query
# of one fixpoint kind as a definite system with universal premises; a greatest-fixpoint query goes through its
# dual) and written as OUT_DIR/<name>_<label>.smt2.  The label is the file's expected verdict in this format, read
# through the correspondence the printed system states in its first line: a safety game (greatest fixpoints) is
# printed through its dual and is satisfiable iff the query is valid (REAL `sat`), a reachability game (least
# fixpoints) is printed directly and is satisfiable iff the query is invalid (REAL `unsat`); `unlabelled` when EXPECTED
# (script/issy_expected.txt's format: the source file, then the two artifacts' annotations and, optionally, the
# source paper's) has none for the game or its annotations disagree.  A game the printer refuses (a query mixing least and greatest
# fixpoints, or a premise outside the UCHC reader's syntax) is listed with the printer's reason and not written.
#
# issy's `from l` leaves the initial variables free, and its encoding quantifies them universally in the query
# ("the system wins from every valuation"); the printed system keeps that reading, so a game whose source means
# "from one valuation" would be labelled by a different question: check one game with a known verdict before
# trusting a batch.
#
# Writes OUT_DIR/STATUS.tsv (`name  outcome  label  detail`, outcome generated / refused / failed; the label is `-`
# for a game that is not written, since only a printed system says which verdict its sat stands for) and ends with
# `DONE generated=.. refused=.. failed=..`; exit 1 when anything failed.  Run from the repository root.
set -u
BIN=./_build/default/main.exe; EXP=script/issy_expected.txt
while [ $# -gt 0 ]; do
  case $1 in
  -b) BIN=$2; shift 2 ;;
  -e) EXP=$2; shift 2 ;;
  -*) sed -n '2,24p' "$0"; exit 2 ;;
  *) break ;;
  esac
done
[ $# -ge 2 ] || { sed -n '2,24p' "$0"; exit 2; }
IN=$1; OUT=$2; shift 2
[ -x "$BIN" ] || { echo "gen_issy_uchc: no $BIN" >&2; exit 2; }
mkdir -p "$OUT" || exit 2
tmp=$(mktemp -d) || exit 2; trap 'rm -rf "$tmp"' EXIT
printf '["Printer",{"muclp_format":["UCHC"]}]\n' > "$tmp/printer.json"
if [ $# -gt 0 ]; then names=("$@"); else mapfile -t names < <(ls "$IN" | sed -n 's/\.hes$//p'); fi
printf '# name\toutcome\tlabel\tdetail\n' > "$OUT/STATUS.tsv"
gen=0; ref=0; fail=0
for n in "${names[@]}"; do
  # the source's annotations (thesis artifact, TACAS 2026 artifact, optionally the source paper); the one
  # label they share when the others are `-`, none where two disagree
  exp=$(awk -F'\t' -v n="$n" '!/^#/ { src = $1; sub(/\.[^.]*$/, "", src)
          if (src == n) { v = "-"; for (i = 2; i <= NF; i++) if ($i != "-") { if (v == "-") v = $i; else if (v != $i) v = "?" }
                          if (v != "?") print v; exit } }' "$EXP" 2>/dev/null)
  # set for every game: a refused or failed one has no label, and a value left over from the previous game would
  # give it that game's
  label=-
  timeout 120 "$BIN" -c "$tmp/printer.json" -p muclp "$IN/$n.hes" > "$tmp/out" 2> "$tmp/err"
  st=$?
  if [ $st -eq 0 ] && head -1 "$tmp/out" | grep -q '^; UCHC form'; then
    # the system's sat stands for the query's verdict its first line names: a safety game (greatest fixpoints,
    # printed through its dual) is satisfiable iff the query is valid, a reachability game (least fixpoints,
    # printed directly) iff it is invalid
    if head -1 "$tmp/out" | grep -q 'iff the query is valid'; then pos=REAL; else pos=UNREAL; fi
    case $exp in REAL|UNREAL) if [ "$exp" = "$pos" ]; then label=sat; else label=unsat; fi ;; *) label=unlabelled ;; esac
    { echo "; $n: the UCHC form of script/gen_issy_hes.py's $n.hes, printed by main.exe (muclp_format UCHC)"
      [ $label = unlabelled ] || echo "; expected: $label (the source's annotation: ${exp})"
      cat "$tmp/out"; } > "$OUT/${n}_$label.smt2"
    printf '%s\tgenerated\t%s\t-\n' "$n" "$label" >> "$OUT/STATUS.tsv"; gen=$((gen + 1))
  elif grep -q -i 'form of this muCLP\|refus' "$tmp/err" "$tmp/out"; then
    printf '%s\trefused\t%s\t%s\n' "$n" "$label" "$(grep -h -i -m1 'form of\|refus' "$tmp/err" "$tmp/out" | tr '\t' ' ' | cut -c1-300)" >> "$OUT/STATUS.tsv"
    ref=$((ref + 1))
  else
    printf '%s\tfailed\t%s\tstatus %s: %s\n' "$n" "$label" "$st" "$(tail -1 "$tmp/err" | tr '\t' ' ' | cut -c1-300)" >> "$OUT/STATUS.tsv"
    fail=$((fail + 1))
  fi
done
echo "DONE generated=$gen refused=$ref failed=$fail"
[ $fail -eq 0 ]
