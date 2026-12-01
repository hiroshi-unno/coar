#!/usr/bin/env bash
# Write the QFL twin (`-p qfl`, .qhes) of each pGCL program (`-p pgcl`, .pgcl) or SGCL program (`-p sgcl`, .sgcl) of a
# directory, as CoAR's own frontend reduces it: the QFL problem is what `main.exe -c ./config/solver/printer.json -p
# pgcl FILE` (or `-p sgcl`) prints, so the .qhes asks exactly the question the program asks (the same equations, sorts,
# argument domains and query), and a difference between solving the two formats is the solver's, never a
# transcription's.
#
#   script/gen_qhes_from_pgcl.sh [--check] [--pin FILE] [--queries FILE] SRC_DIR QHES_DIR
#
# Run from the repository root; needs main.exe built (BIN, default ./_build/default/main.exe).  Each PGCL_DIR/STEM.pgcl
# gives QHES_DIR/STEM.qhes: a `/* ... */` comment saying the file is generated (from which program, by which command,
# how to regenerate it), the program's leading comment block (its `#` lines) as a second `/* ... */` comment, then the
# printed problem.  The program's comment is about the program and is copied as it is, so it must stand on its own in
# a published tree: what the program models and whom it is credited to, never a tracking status.  FETCH_ENTRY (set by
# script/fetch_benchmarks.sh to its entry's name) names the entry that regenerates the file.  A program with several
# queries (or a vector of bounds) prints them as one query with vectors (`<= [b1; ...; bn]` and a post-expectation whose
# body is `[e1; ...; en]`) when they differ only there, and otherwise as several queries of one system of equations, each
# after a `// component i of n` line; `-p qfl` reads either back as the program's problems in order.  Each output is read back with `-p qfl`
# before it is placed: one that does not read back is a failure (exit 1), named on a READ BACK FAILED line.
# QHES_DIR/MANIFEST.tsv records the command, the entry that regenerates the set and, per file, the sha256 of source
# and output.  QHES_DIR must be absent or empty.  script/fetch_benchmarks.sh runs this for a corpus whose .qhes twins it
# generates instead of tracking them.
# --pin FILE compares every output with FILE (source path <TAB> sha256 of the output): a difference, a missing or an
#   extra output is listed and the script exits with status 3 (the files are still placed).  PIN_WRITE=FILE writes a
#   pin from this run instead; a new pin is a decision, taken when the frontend or the printer changes on purpose.
# --queries FILE takes the programs from FILE instead of SRC_DIR/*.{pgcl,sgcl}: one line per program, `PATH<TAB>QUERY`
#   (PATH relative to SRC_DIR, possibly in a subdirectory; # lines are comments), and prints each with the line QUERY
#   appended to its text -- the bound to ask, for programs whose source states none (an upstream corpus kept
#   verbatim; an SGCL bound is `?Ex[e] >= v`).  The output stem is PATH less its extension with each `/` read as `_`
#   (polar/geometric.sgcl -> polar_geometric.qhes).  A program FILE does not name is not generated.  A line with no
#   QUERY (no tab) selects a program that states its own query and prints it as it is.
# --check writes nothing: it prints each file whose generated text differs from QHES_DIR/STEM.qhes (or which is
#   missing) and exits 1 if any does.
# Exit 0 done, 1 a printer failure or (with --check) a difference, 2 usage, 3 a difference from the pin.
set -u
export LC_ALL=C
check=0 pin="" queries=""
while [ $# -gt 0 ]; do
  case $1 in
    --check) check=1; shift ;;
    --pin) pin=${2:?--pin FILE}; shift 2 ;;
    --queries) queries=${2:?--queries FILE}; shift 2 ;;
    *) break ;;
  esac
done
[ $# -eq 2 ] || { sed -n '8p' "$0" >&2; exit 2; }
src=$1 dst=$2
# GEN_CHECK_ONLY=1 generates nothing (no main.exe needed): it compares a QHES_DIR placed earlier (a copy from
# script/gen_cache.py, which script/fetch_benchmarks.sh checks this way before using it) with the --pin FILE as a
# generation would -- each program its MANIFEST.tsv lists by the sha256 of QHES_DIR/STEM.qhes as placed (missing: -),
# and every other .qhes there as an extra output -- and exits 0 when they agree (or there is no --pin), 3 when they
# differ, 1 when QHES_DIR has no MANIFEST.tsv.
if [ -n "${GEN_CHECK_ONLY:-}" ]; then
  [ -f "$dst/MANIFEST.tsv" ] || { echo "gen_qhes_from_pgcl: $dst/MANIFEST.tsv is missing: not an output of this script" >&2; exit 1; }
  if [ -z "$pin" ]; then echo "no --pin: nothing to check $dst against"; exit 0; fi
  [ -f "$pin" ] || { echo "gen_qhes_from_pgcl: no pin $pin" >&2; exit 1; }
  placed=$(mktemp) && named=$(mktemp) || exit 2
  trap 'rm -f "$placed" "$named"' EXIT
  # a manifest row's source path is SRC_DIR/REL and its output STEM.qhes, STEM being REL less its extension with each
  # `/` read as `_`, as the generation names it
  grep -v '^#' "$dst/MANIFEST.tsv" | cut -f1 | sed '/^$/d' | while IFS= read -r f; do
    rel=${f#"$src"/}; stem=$(printf '%s' "${rel%.*}" | tr / _)
    printf '%s.qhes\n' "$stem" >> "$named"
    if [ -f "$dst/$stem.qhes" ]; then printf '%s\t%s\n' "$f" "$(sha256sum < "$dst/$stem.qhes" | cut -d' ' -f1)"
    else printf '%s\t-\n' "$f"; fi
  done > "$placed"
  for o in "$dst"/*.qhes; do
    [ -f "$o" ] && ! grep -qxF "$(basename "$o")" "$named" && printf 'extra output %s\t%s\n' "$o" "$(sha256sum < "$o" | cut -d' ' -f1)" >> "$placed"
  done
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 <(grep -v '^#' "$pin" | sort) <(sort "$placed") | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "$dst DIFFERS FROM THE PIN $pin ($(printf '%s\n' "$diffs" | wc -l) files; pinned, placed):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "$dst: every placed output matches the pin $pin ($(wc -l < "$placed") files)"
  exit 0
fi
BIN=${BIN:-./_build/default/main.exe}
[ -x "$BIN" ] || { echo "gen_qhes_from_pgcl: no $BIN (build main.exe first)" >&2; exit 2; }
[ -d "$src" ] || { echo "gen_qhes_from_pgcl: no directory $src" >&2; exit 2; }
if [ $check -eq 0 ]; then
  if [ -d "$dst" ] && [ -n "$(ls -A "$dst" 2>/dev/null)" ]; then
    echo "gen_qhes_from_pgcl: $dst is not empty" >&2; exit 2; fi
  mkdir -p "$dst" || exit 2
fi
[ -z "$queries" ] || [ -f "$queries" ] || { echo "gen_qhes_from_pgcl: no file $queries" >&2; exit 2; }
tmp=$(mktemp) && body=$(mktemp) && list=$(mktemp) && withq=$(mktemp) && rb=$(mktemp) || exit 2
trap 'rm -f "$tmp" "$body" "$list" "$withq" "$rb" "$rb.qhes"' EXIT
# the programs, one `PATH<TAB>QUERY` line each (QUERY empty: the program as it is)
if [ -n "$queries" ]; then
  grep -v -e '^#' -e '^[[:space:]]*$' "$queries" > "$list"
else
  for f in "$src"/*.pgcl "$src"/*.sgcl; do [ -e "$f" ] && printf '%s\t\n' "$(basename "$f")"; done > "$list"
fi
fail=0 n=0
while IFS=$'\t' read -r rel query; do
  f=$src/$rel
  [ -f "$f" ] || { echo "gen_qhes_from_pgcl: no program $f" >&2; fail=1; continue; }
  case $f in
    *.pgcl) prob=pgcl ;;
    *.sgcl) prob=sgcl ;;
    *) echo "gen_qhes_from_pgcl: neither .pgcl nor .sgcl: $f" >&2; fail=1; continue ;;
  esac
  stem=$(printf '%s' "${rel%.*}" | tr / _)
  input=$f
  if [ -n "$query" ]; then
    { cat "$f"; printf '\n%s\n' "$query"; } > "$withq.$prob" || exit 2
    input=$withq.$prob
  fi
  (
    # what the file is: generated, from which program, by which command, and how to regenerate it
    printf '/* Generated from the %s program %s\n' "$([ $prob = pgcl ] && echo pGCL || echo SGCL)" "$f"
    printf '   by CoAR'"'"'s frontend and printer: main.exe -c ./config/solver/printer.json -p %s <program>%s.\n' "$prob" \
      "${query:+, with the query \`$query\` appended}"
    if [ -n "${FETCH_ENTRY:-}" ]; then printf '   Regenerate it with script/fetch_benchmarks.sh %s. */\n' "$FETCH_ENTRY"
    else printf '   Regenerate it with script/gen_qhes_from_pgcl.sh. */\n'; fi
    # the leading `#` block: "# text" -> "text", a bare "#" -> an empty line; the first line opens the comment,
    # the others are indented under it, the last closes it
    sed -n '/^#/!q;p' "$f" | sed -E 's/^# ?//' |
      awk '{ l[NR] = $0 } END { for (i = 1; i <= NR; i++) {
               s = (i == 1 ? "/* " : (l[i] == "" ? "" : "   ")) l[i]; if (i == NR) s = s " */"; print s } }'
    timeout 60 "$BIN" -c ./config/solver/printer.json -p $prob "$input" 2>/dev/null
    rc=$?
    [ $rc -eq 0 ] || echo "gen_qhes_from_pgcl: PRINT FAILED rc=$rc: $f" >&2
    exit $rc
  ) > "$tmp" || { fail=1; continue; }
  # the QFL reader must take what was printed (the reader picks the format by the extension)
  cp "$tmp" "$rb.qhes" && timeout 60 "$BIN" -c ./config/solver/printer.json -p qfl "$rb.qhes" > /dev/null 2> "$rb" || {
    echo "gen_qhes_from_pgcl: READ BACK FAILED: $f: $(tr '\n' ' ' < "$rb" | cut -c1-300)" >&2; fail=1; continue; }
  n=$((n + 1))
  if [ $check -eq 1 ]; then
    cmp -s "$tmp" "$dst/$stem.qhes" || { echo "DIFFERS: $dst/$stem.qhes"; fail=1; }
  else
    cp "$tmp" "$dst/$stem.qhes" || fail=1
    printf '%s\t%s\t%s\n' "$f" "$(sha256sum < "$input" | cut -d' ' -f1)" "$(sha256sum < "$tmp" | cut -d' ' -f1)" >> "$body"
  fi
done < "$list"
rm -f "$withq".*
if [ $check -eq 1 ]; then
  echo "gen_qhes_from_pgcl: $n generated and compared with $dst, $([ $fail -eq 0 ] && echo OK || echo DIFFERENT)"
  exit $fail
fi
{ echo "# $src as QFL problems, CoAR's pGCL/SGCL frontend and printer (script/gen_qhes_from_pgcl.sh)"
  echo "# regenerate: script/fetch_benchmarks.sh ${FETCH_ENTRY:-<the entry that runs script/gen_qhes_from_pgcl.sh>}"
  echo "# command: main.exe -c ./config/solver/printer.json -p pgcl|sgcl <source>, after the source's leading comment${queries:+; queries appended from $queries (sha256_source is of the program with its query)}"
  echo "# source_path	sha256_source	sha256_output"
  cat "$body"; } > "$dst/MANIFEST.tsv"
echo "$dst: $n QFL problems written$([ $fail -eq 0 ] || echo ', with printer failures')"
[ $fail -eq 0 ] || exit 1
if [ -n "${PIN_WRITE:-}" ]; then
  { echo "# outputs of script/gen_qhes_from_pgcl.sh, pinned: source_path<TAB>sha256 of the output"
    echo "# rewritten by a run with PIN_WRITE=<this file>; every regeneration compares its outputs with it"
    cut -f1,3 "$body"; } > "$PIN_WRITE"
  echo "wrote the pin $PIN_WRITE ($n outputs)"
fi
if [ -n "$pin" ]; then
  diffs=$(join -t $'\t' -a1 -a2 -e - -o 0,1.2,2.2 <(grep -v '^#' "$pin" | sort) <(cut -f1,3 "$body" | sort) | awk -F'\t' '$2 != $3')
  if [ -n "$diffs" ]; then
    echo "DIFFERS FROM THE PIN $pin ($(printf '%s\n' "$diffs" | wc -l) files; pinned, this run):"
    printf '%s\n' "$diffs" | awk -F'\t' '{ print "  " $1 "  " $2 "  " $3 }'
    exit 3
  fi
  echo "every output matches the pin $pin"
fi
