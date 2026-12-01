#!/bin/bash
# Write the CHC form of each relational verification program of benchmarks/OCaml/relational/cav2017 (the benchmarks of
# Unno, Torii and Sakamoto, "Automating Induction for Solving Horn Clauses", CAV 2017,
# https://doi.org/10.1007/978-3-319-63390-9_30; tracked as OCaml), as CoAR's RCaml frontend reduces it, so that the
# OCaml program is the single source of this form and a difference between solving the two is the solver's, never a
# transcription's.
#
#   script/gen_chc_relational_cav2017.sh [OUT]   generate into OUT (default benchmarks/CHC/relational/cav2017, which is
#                                                ignored); script/fetch_benchmarks.sh chc-relational-cav2017 runs this
#                                                and checks OUT against script/fetch/chc-relational-cav2017.manifest
#   script/gen_chc_relational_cav2017.sh OUT STEM...
#                                                generate only SRC/<STEM>.ml for each STEM (a source that is not there
#                                                is an error), as a test that needs one generated file does
#
# Needs main.exe built (BIN, default ./_build/default/main.exe, else ./main.exe); run from the repository root.
# Each source SRC/<stem>.ml gives OUT/<stem>.smt2: four comment lines naming the paper, the source and the command,
# then what
#   main.exe -c <printer config> -p ml <source>
# writes to stdout up to its `(exit)` line (RCaml's verdict line for the printed assertion follows it), where the printer configuration is config/solver/rcaml_wopp_printer.json's (the constraints as
# RCaml generates them, before any preprocessing) with the two fields config/solver/rcaml_mucyc_relational.json sets
# for these programs: `check_main_asserts` (a program whose property is an `assert` in `main` is checked as if it
# asserted main's simple type) and `enable_pvar_elim` off.  So the clauses are the ones the relational route of the
# OCaml program hands its constraint solver.
# A source the frontend does not reduce to clauses (a nonzero exit status, or no `(check-sat)` in the output) is
# reported on a `not converted:` line with the last line of its diagnostics and written nowhere; the manifest pins
# which sources are converted, so a change in that set is a manifest difference.
set -u
export LC_ALL=C
OUT=${1:-benchmarks/CHC/relational/cav2017}
[ $# -gt 0 ] && shift
BIN=${BIN:-./_build/default/main.exe}
[ -x "$BIN" ] || BIN=./main.exe
SRC=benchmarks/OCaml/relational/cav2017
die() { echo "gen_chc_relational_cav2017: $*" >&2; exit 1; }
[ -x "$BIN" ] || die "no main.exe (build it first)"
[ -d "$SRC" ] || die "no $SRC (run from the repository root)"
sources=()
if [ $# -eq 0 ]; then sources=("$SRC"/*.ml)
else for stem in "$@"; do [ -f "$SRC/$stem.ml" ] || die "no $SRC/$stem.ml"; sources+=("$SRC/$stem.ml"); done
fi
if [ -d "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then die "$OUT is not empty"; fi
mkdir -p "$OUT" || exit 1
tmp=$(mktemp -d) || exit 1; trap 'rm -rf "$tmp"' EXIT
python3 -I - config/solver/rcaml_wopp_printer.json "$tmp/printer.json" <<'PY' || die "cannot write the printer configuration"
import json, sys
name, cfg = json.load(open(sys.argv[1]))
assert name == "RCaml", name
cfg["check_main_asserts"] = True
cfg["enable_pvar_elim"] = False
json.dump([name, cfg], open(sys.argv[2], "w"), indent=1)
PY
written=0; failed=0
for f in "${sources[@]}"; do
  stem=$(basename "$f" .ml)
  "$BIN" -c "$tmp/printer.json" -p ml "$f" > "$tmp/out" 2> "$tmp/err"
  rc=$?
  if [ $rc -ne 0 ] || ! grep -q '^(check-sat)' "$tmp/out"; then
    echo "not converted: $f (exit status $rc; $(grep -v '^[[:space:]]*$' "$tmp/err" | tail -n 1 | head -c 300))"
    failed=$((failed + 1)); continue
  fi
  { echo '; Unno, Torii, Sakamoto, "Automating Induction for Solving Horn Clauses", CAV 2017,'
    echo "; https://doi.org/10.1007/978-3-319-63390-9_30: the program $f as CHC, printed by"
    echo "; main.exe -c <rcaml_wopp_printer.json with check_main_asserts, without enable_pvar_elim> -p ml (the clauses"
    echo "; RCaml's relational route solves); script/fetch_benchmarks.sh chc-relational-cav2017 regenerates it."
    # the problem only: RCaml's verdict line for the printed assertion follows `(exit)` on stdout
    awk '{ print } /^\(exit\)/ { exit }' "$tmp/out"; } > "$OUT/$stem.smt2"
  written=$((written + 1))
done
echo "$OUT: $written CHC files written, $failed sources not converted"
