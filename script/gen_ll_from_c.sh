#!/bin/bash
# Compile tracked C reproducers to the LLVM IR files that sit beside them, with one pinned clang 19.
#
#   script/gen_ll_from_c.sh MANIFEST DEST
#
# MANIFEST is a fetch manifest (script/fetch/<entry>.manifest): one `source.c <TAB> destination.ll <TAB> sha256` line per
# output, both paths from the repository root.  Every destination is (re)written; nothing else is touched.  DEST is the
# entry's directory, only checked to exist (the outputs sit beside tracked sources, so the fetch decides presence by the
# manifest's destinations, not by DEST being empty).  script/fetch_benchmarks.sh c-concurrency-ll and llvm-simple-ll
# run this; run it from the repository root.
#
# WHAT IS RUN, per source, in the source's directory with the tree mounted read-only at /w:
#   clang-19 -S -emit-llvm -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off -g
#            -fdebug-compilation-dir=. [-m32] [-fsanitize=shift-base -fsanitize-trap=shift-base] SOURCE.c -o OUTPUT.ll
# -O0 without optnone leaves the IR as clang writes it and lets a later pass run; -fno-finite-loops keeps a loop with no
# side effect (the C11 forward-progress assumption would let clang delete it, and the reproducers' non-terminating loops
# are exactly that); -ffp-contract=off keeps a*b+c two roundings; -g gives the frontend source locations for witnesses.
# -fdebug-compilation-dir=. records the directory as "." so the bytes do not depend on where the tree is checked out.
# -m32 (an i386 target: 32-bit long and pointers) for every source under benchmarks/C/concurrency/ and for the sources
# listed in M32 below; the rest are compiled for x86_64.  The shift-base trap (a signed left shift into the sign bit
# becomes a call of llvm.ubsantrap, which the LLVM frontend reads as undefined behaviour, as the C routes compile every
# program) for the sources listed in SHIFT_TRAP below, whose expected answers are about that shift.
#
# THE COMPILER IS PINNED, so that the manifest's sha256 holds byte for byte on any machine with Docker: the image is
# Ubuntu 24.04 pinned by digest, with clang-19 and the i386 C library headers installed from Ubuntu's snapshot archive
# at a fixed date (script/fetch/clang19.Dockerfile), giving Ubuntu's clang 19.1.1 (1ubuntu1~24.04.2) and glibc 2.39's
# headers.  The headers matter, not only the compiler: <pthread.h> fixes the types the concurrency reproducers' IR
# declares.  The image is built when absent (about 520 MB; about 18 minutes, the snapshot archive being slow) and tagged with the Dockerfile's sha256, so an
# edit to it builds a new image.  CLANG19_IMAGE names another image (unpinned: the manifest check then says whether its
# output agrees).
set -u
M=${1:?usage: gen_ll_from_c.sh MANIFEST DEST}; DEST=${2:?usage: gen_ll_from_c.sh MANIFEST DEST}
[ -f "$M" ] || { echo "gen_ll_from_c: no manifest $M" >&2; exit 2; }
[ -d "$DEST" ] || { echo "gen_ll_from_c: no directory $DEST" >&2; exit 2; }
command -v docker > /dev/null || { echo "gen_ll_from_c: needs Docker (the pinned clang 19 image, script/fetch/clang19.Dockerfile)" >&2; exit 1; }
# x86_64 by default; these LLVM/*/simple sources are read as i386 programs (their names and expected answers assume
# 32-bit long or pointers)
M32="benchmarks/LLVM/safety/simple/witness_ground_reached_states_true.c benchmarks/LLVM/safety/simple/witness_resolved_assert_helper_true.c"
# compiled with the shift-base trap: the reading of an undefined left shift is what these test
SHIFT_TRAP="benchmarks/C/termination/simple/rejected_left_shift_guards_loop_true-termination_false-termination-arbitrary.c"
DF=script/fetch/clang19.Dockerfile
IMG=${CLANG19_IMAGE:-coar-clang19:$(sha256sum < "$DF" | cut -c1-12)}
if ! docker image inspect "$IMG" > /dev/null 2>&1; then
  [ -z "${CLANG19_IMAGE:-}" ] || { echo "gen_ll_from_c: image $IMG not present" >&2; exit 1; }
  echo "   building $IMG from $DF"
  docker build -q -t "$IMG" - < "$DF" > /dev/null || { echo "gen_ll_from_c: FAILED to build $IMG" >&2; exit 1; }
fi
stage=$(mktemp -d) || exit 1
trap 'rm -rf "$stage"' EXIT
# one container for every source: a script of `cd DIR && clang-19 ... -o /o/N.ll` lines, N the manifest line number
FL="-S -emit-llvm -O0 -Xclang -disable-O0-optnone -fno-finite-loops -ffp-contract=off -g -fdebug-compilation-dir=."
i=0
while IFS=$'\t' read -r src dst _; do
  case $src in '' | '#'*) continue ;; esac
  i=$((i + 1))
  [ -f "$src" ] || { echo "gen_ll_from_c: source $src missing" >&2; exit 1; }
  m=""; case "$src" in benchmarks/C/concurrency/*) m=-m32 ;; esac
  case " $M32 " in *" $src "*) m=-m32 ;; esac
  case " $SHIFT_TRAP " in *" $src "*) m="$m -fsanitize=shift-base -fsanitize-trap=shift-base" ;; esac
  printf 'cd /w/%q && clang-19 %s %s %q -o /o/%d.ll || echo "FAILED %s" >&2\n' "$(dirname "$src")" "$FL" "$m" "$(basename "$src")" "$i" "$src"
  printf '%d\t%s\n' "$i" "$dst" >> "$stage/map"
done < "$M" > "$stage/run.sh"
docker run --rm --network none -u "$(id -u):$(id -g)" -v "$PWD:/w:ro" -v "$stage:/o" "$IMG" sh /o/run.sh 2> "$stage/err"
rc=$?
if [ $rc -ne 0 ] || grep -q '^FAILED' "$stage/err"; then
  echo "gen_ll_from_c: clang failed (docker rc=$rc):" >&2; head -20 "$stage/err" >&2; exit 1
fi
n=0
while IFS=$'\t' read -r k dst; do
  [ -s "$stage/$k.ll" ] || { echo "gen_ll_from_c: no output for $dst" >&2; exit 1; }
  mkdir -p "$(dirname "$dst")" && cp "$stage/$k.ll" "$dst" || exit 1
  n=$((n + 1))
done < "$stage/map"
echo "   wrote $n .ll files with $IMG"
