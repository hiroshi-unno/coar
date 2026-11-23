#!/bin/bash
# install_z3_nightly.sh -- build Z3 at a fixed commit, with its OCaml bindings, into a NEW opam switch that is a
# copy of an existing one without opam's z3 package.  The existing switch is never modified.
#
#   script/install_z3_nightly.sh [-c COMMIT] [-s NEW_SWITCH] [-f FROM_SWITCH] [-w WORKDIR] [-j JOBS] [-k] [-R REVERT]
#
#   -c  Z3 commit to build (default: the commit the `Nightly` tag named on 2026-11-08, 8573212ffe..., "#11612")
#   -s  name of the switch to create (default: z3-<first 7 hex digits of COMMIT>); refused if it exists, unless
#       WORKDIR records that this script created it (an interrupted run is resumed rather than restarted)
#   -f  switch whose package set is copied (default: the current switch)
#   -w  work directory for the export, the sources and the build tree (default: ./z3_install_<7 digits>)
#   -j  parallel jobs for opam and for the Z3 build (default 4)
#   -k  keep the Z3 build tree (default: delete it after the install, which also proves nothing links into it)
#   -R  revert this Z3 commit (an ancestor of COMMIT) in the sources before building: a build that leaves out one
#       upstream change, for measuring what that change costs; the switch name should say so
#
# Prints one last line `INSTALL_Z3 OK switch=<name> ...` or `INSTALL_Z3 FAILED: <step>`; the exit status is 0 only
# with OK.
#
# What it guarantees, and why each step is written the way it is:
#   1. The new switch holds FROM's packages at FROM's exact versions and pins (`opam switch export --freeze --full`),
#      minus opam's `z3` package, which would otherwise be built from opam's recipe.  Opam's recipe uses Z3's
#      `scripts/mk_make.py`, which recent Z3 trees no longer ship, so this script is the only way to such a build
#      until opam packages a CMake-based z3.  Opam does not know about the Z3 installed in step 4: an
#      `opam install` of something that depends on `z3` would put opam's z3 over it.
#   2. Z3's CMake build needs cmake >= 3.26.  If the cmake on PATH is older, Kitware's 3.31.6 binary release is
#      unpacked into WORKDIR after its SHA-256 is checked against the value below.
#   3. libz3 is installed into <switch>/lib and the OCaml bindings are linked against THAT copy
#      (Z3_EXTERNAL_LIBZ3), so the stub library, and every program linked with it, records <switch>/lib as its
#      library path.  Without this, the bindings record the Z3 build directory as their rpath (the bindings'
#      ocamlmklib line takes `-dllpath <libz3 dir>`), and every CoAR binary depends on that build tree staying.
#      The check at the end refuses a stub library whose rpath names WORKDIR.
#   4. Z3's build runs a cross-domain finalizer program after building the bindings, with LD_LIBRARY_PATH set
#      to the libz3 directory only.  Where the C++ compiler's libstdc++ is not the system's (EC2 hosts: gcc 13
#      in /usr/local, an older /lib64/libstdc++.so.6), that program loaded the system's libstdc++ and failed
#      with "GLIBCXX_3.4.32 not found".  For the duration of the build a link to the compiler's libstdc++ is
#      placed beside libz3 in <switch>/lib and removed afterwards; libz3 itself carries the compiler's library
#      directory in its install rpath, so it finds the libstdc++ it was built against at run time.
set -u
COMMIT=8573212ffea377844c322487224accff54809594
NEW=""; FROM=""; WORK=""; JOBS=4; KEEP=0; REVERT=""
CMAKE_MIN=3.26
CMAKE_VER=3.31.6
CMAKE_SHA256=5a1133ff103c71eb5120e2cc3de922733e7d8a26a98ae716397e8676adb367bf  # cmake-3.31.6-linux-x86_64.tar.gz
while getopts "c:s:f:w:j:kR:" o; do
  case $o in c) COMMIT=$OPTARG ;; s) NEW=$OPTARG ;; f) FROM=$OPTARG ;; w) WORK=$OPTARG ;; j) JOBS=$OPTARG ;;
    k) KEEP=1 ;; R) REVERT=$OPTARG ;; *) echo "usage: $0 [-c COMMIT] [-s NEW_SWITCH] [-f FROM_SWITCH] [-w WORKDIR] [-j JOBS] [-k] [-R REVERT]"; exit 2 ;; esac
done
short=${COMMIT:0:7}
[ -n "$NEW" ] || NEW=z3-$short
[ -n "$FROM" ] || FROM=$(opam switch show) || { echo "INSTALL_Z3 FAILED: no current switch"; exit 1; }
[ -n "$WORK" ] || WORK=$PWD/z3_install_$short
die () { echo "INSTALL_Z3 FAILED: $*"; exit 1; }
step () { echo "== $(date '+%F %T') $*"; }

opam switch list --short | grep -qxF "$FROM" || die "source switch $FROM does not exist"
mkdir -p "$WORK" || die "mkdir $WORK"
WORK=$(cd "$WORK" && pwd) || die "cd $WORK"
cd "$WORK" || die "cd $WORK"
marker=$WORK/.switch_created_by_install_z3_nightly.$NEW

# 1. the new switch: FROM's package set without z3
if opam switch list --short | grep -qxF "$NEW"; then
  [ -e "$marker" ] || die "switch $NEW exists and was not created by this script in $WORK: refusing to modify it"
  step "switch $NEW exists (created by an earlier run of this script): resuming"
else
  step "export $FROM, without z3"
  opam switch export --freeze --full --switch="$FROM" from.export || die "opam switch export"
  grep -vE '^  "z3\.[^"]*"$' from.export > new.export
  grep -qE '^  "z3\.' new.export && die "new.export still lists z3"
  step "create switch $NEW and import $(grep -c . new.export) export lines"
  opam switch create "$NEW" --empty --no-switch -y || die "opam switch create $NEW"
  touch "$marker"
fi
if [ ! -e "$WORK/.imported.$NEW" ]; then
  opam switch import new.export --switch="$NEW" -y -j "$JOBS" || die "opam switch import (rerun this script to resume)"
  touch "$WORK/.imported.$NEW"
fi
eval "$(opam env --switch="$NEW" --set-switch)" || die "opam env $NEW"
PREFIX=$OPAM_SWITCH_PREFIX
[ -n "$PREFIX" ] && [ -d "$PREFIX" ] || die "switch prefix of $NEW"
ocamlfind query z3 > /dev/null 2>&1 && [ ! -e "$WORK/.installed.$NEW" ] && die "switch $NEW already has a z3 package"

# 2. cmake >= 3.26
CM=$(command -v cmake || true)
ver_ge () { [ "$(printf '%s\n%s\n' "$2" "$1" | sort -V | head -1)" = "$2" ]; }
if [ -z "$CM" ] || ! ver_ge "$($CM --version | head -1 | awk '{print $3}' | sed 's/-.*//')" "$CMAKE_MIN"; then
  step "cmake on PATH is missing or older than $CMAKE_MIN: using Kitware's $CMAKE_VER"
  t=cmake-$CMAKE_VER-linux-x86_64
  if [ ! -x "$t/bin/cmake" ]; then
    curl -sSfLO "https://github.com/Kitware/CMake/releases/download/v$CMAKE_VER/$t.tar.gz" || die "cmake download"
    echo "$CMAKE_SHA256  $t.tar.gz" | sha256sum -c - || die "cmake tarball checksum"
    tar xzf "$t.tar.gz" && rm -f "$t.tar.gz" || die "cmake unpack"
  fi
  CM=$WORK/$t/bin/cmake
fi
step "cmake: $CM ($($CM --version | head -1))"

# 3. Z3 sources at COMMIT
if [ ! -d z3src/.git ]; then
  git init -q z3src && git -C z3src remote add origin https://github.com/Z3Prover/z3.git || die "git init"
fi
if [ "$(git -C z3src rev-parse -q --verify HEAD 2>/dev/null)" != "$COMMIT" ]; then
  git -C z3src fetch -q --depth 1 origin "$COMMIT" && git -C z3src checkout -q FETCH_HEAD || die "fetch $COMMIT"
fi
[ "$(git -C z3src rev-parse HEAD)" = "$COMMIT" ] || die "z3src is not at $COMMIT"
step "z3 source at $(git -C z3src log -1 --format='%H %cd %s')"
if [ -n "$REVERT" ] && [ ! -e "$WORK/.reverted" ]; then
  git -C z3src fetch -q --depth 2 origin "$REVERT" || die "fetch $REVERT"
  git -C z3src diff "$REVERT^" "$REVERT" | git -C z3src apply -R --index || die "revert of $REVERT does not apply"
  touch "$WORK/.reverted"; step "reverted $REVERT ($(git -C z3src diff --cached --stat | tail -1))"
fi

# 4. build and install
# Z3 includes <format>, which needs GCC 13 or later: prefer g++-13 where the default g++ is older (Ubuntu 22.04)
CXX=${CXX:-$(command -v g++-13 || command -v g++ || command -v c++)}
CC=${CC:-$(command -v gcc-13 || command -v gcc || command -v cc)}
export CC CXX
stdcxx=$(readlink -f "$($CXX -print-file-name=libstdc++.so.6)")
gcclib=""
case "$stdcxx" in
  /lib/*|/lib64/*|/usr/lib/*|/usr/lib64/*|"") ;;      # the system's own libstdc++: nothing to point at
  /*) gcclib=$(dirname "$stdcxx") ;;
esac
rpath="$PREFIX/lib"; [ -n "$gcclib" ] && rpath="$rpath;$gcclib"
step "compiler $CXX, libstdc++ $stdcxx, libz3 install rpath '$rpath'"
"$CM" -S z3src -B z3build -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_INSTALL_PREFIX="$PREFIX" -DCMAKE_INSTALL_LIBDIR=lib -DCMAKE_INSTALL_RPATH="$rpath" \
  -DZ3_BUILD_OCAML_BINDINGS=ON -DZ3_EXTERNAL_LIBZ3="$PREFIX/lib" \
  -DZ3_OCAML_PACKAGE_INSTALLDIR=lib/z3 -DZ3_OCAML_STUB_INSTALLDIR=lib/stublibs \
  -DZ3_BUILD_PYTHON_BINDINGS=OFF -DZ3_BUILD_TEST_EXECUTABLES=OFF -DZ3_BUILD_DOCUMENTATION=OFF \
  > configure.log 2>&1 || { tail -20 configure.log; die "cmake configure (configure.log)"; }
step "build libz3"
"$CM" --build z3build -j "$JOBS" --target libz3 > build_libz3.log 2>&1 || { tail -20 build_libz3.log; die "libz3 build"; }
# the bindings link against <switch>/lib/libz3; put the library there before building them
cp -a z3build/libz3.so* "$PREFIX/lib/" || die "copy libz3 into $PREFIX/lib"
tmp_link=""
if [ -n "$gcclib" ] && [ ! -e "$PREFIX/lib/libstdc++.so.6" ]; then
  ln -s "$stdcxx" "$PREFIX/lib/libstdc++.so.6" && tmp_link=$PREFIX/lib/libstdc++.so.6
fi
step "build the rest (z3 CLI, OCaml bindings and their post-build checks)"
"$CM" --build z3build -j "$JOBS" > build_all.log 2>&1; rc=$?
[ -n "$tmp_link" ] && rm -f "$tmp_link"
[ $rc -eq 0 ] || { tail -30 build_all.log; die "build (build_all.log)"; }
step "install into $PREFIX"
"$CM" --install z3build > install.log 2>&1 || { tail -20 install.log; die "install (install.log)"; }
touch "$WORK/.installed.$NEW"

# 5. checks: nothing installed may point into WORKDIR
stub=$PREFIX/lib/stublibs/dllz3ml.so
[ -e "$stub" ] || die "no $stub"
for f in "$stub" "$PREFIX/lib/libz3.so" "$PREFIX/bin/z3"; do
  readelf -d "$f" | grep -E 'RPATH|RUNPATH' | grep -qF "$WORK" && die "$f records $WORK in its rpath"
done
ocamlfind ocamlopt -version > /dev/null || die "ocamlfind"
"${OCAMLOBJINFO:-ocamlobjinfo}" "$PREFIX/lib/z3/z3ml.cmxa" | grep -E '^Extra C' | grep -qF "$WORK" \
  && die "z3ml.cmxa records $WORK"
v=$("$PREFIX/bin/z3" --version) || die "z3 --version"
step "ldd of the installed z3 CLI and the stub library:"
ldd "$PREFIX/bin/z3" | grep -E 'z3|stdc'
ldd "$stub" | grep -E 'z3|stdc'
if [ $KEEP -eq 0 ]; then rm -rf z3build; fi
echo "INSTALL_Z3 OK switch=$NEW prefix=$PREFIX commit=$COMMIT${REVERT:+ reverted=$REVERT} version='$v'"
