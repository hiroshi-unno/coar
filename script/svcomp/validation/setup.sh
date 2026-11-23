#! /bin/bash
# Set up a local environment for checking SV-COMP witnesses, without root, apt or docker:
#   - a Python venv with witnesslint's requirements (syntax / format check of a witness);
#   - a Temurin JRE of the major version the validators require;
#   - the UAutomizer and CPAchecker validator releases named in versions.sh (taken from fm-tools).
#
# Everything is placed under $WITNESS_TOOLS_DIR (default ~/.cache/coar-witness-validation), so
# nothing large enters the repository. Re-running skips what is already present; a version change
# in versions.sh installs the new release beside the old one.
# witnesslint itself comes from the sv-witness submodule:
#   git submodule update --init script/svcomp/sv-witness

set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck source=versions.sh
source "${SCRIPT_DIR}/versions.sh"
LINTER_DIR="${SCRIPT_DIR}/../sv-witness/linter"
JRE_URL="https://api.adoptium.net/v3/binary/latest/${JRE_MAJOR}/ga/linux/x64/jre/hotspot/normal/eclipse"

if [ ! -f "${LINTER_DIR}/witnesslinter.py" ]; then
    echo "error: ${LINTER_DIR} is empty; run: git submodule update --init script/svcomp/sv-witness" >&2
    exit 1
fi

mkdir -p "$TOOLS_DIR"
cd "$TOOLS_DIR"

# Python venv. The system python may lack ensurepip (no python3-venv package), so pip is
# bootstrapped with get-pip.py instead of relying on `python3 -m venv` to install it.
if [ ! -x venv/bin/pip ]; then
    rm -rf venv
    python3 -m venv --without-pip venv
    curl -fsSL https://bootstrap.pypa.io/get-pip.py -o get-pip.py
    venv/bin/python get-pip.py -q
    rm -f get-pip.py
fi
venv/bin/pip install -q -r "${LINTER_DIR}/requirements.txt"

fetch_zip() { # dir url md5
    local dir=$1 url=$2 md5=$3
    [ -d "$dir" ] && return 0
    curl -fsSL --retry 5 --retry-delay 10 -o "$dir.zip" "$url"
    echo "$md5  $dir.zip" | md5sum -c --quiet
    rm -rf "$dir.tmp" && mkdir -p "$dir.tmp"
    (cd "$dir.tmp" && unzip -q "../$(basename "$dir").zip")
    # Each archive holds one top-level directory; keep its contents under the versioned name.
    local top
    top=$(find "$dir.tmp" -mindepth 1 -maxdepth 1)
    if [ "$(echo "$top" | wc -l)" -eq 1 ] && [ -d "$top" ]; then mv "$top" "$dir"; else mv "$dir.tmp" "$dir"; fi
    rm -rf "$dir.tmp" "$dir.zip"
}

if [ ! -x "$JRE_DIR/bin/java" ]; then
    curl -fsSL --retry 5 -o jre.tar.gz "$JRE_URL"
    rm -rf "$JRE_DIR" && mkdir -p "$JRE_DIR" && tar -xzf jre.tar.gz -C "$JRE_DIR" --strip-components=1
    rm -f jre.tar.gz
fi

# CPAchecker preprocesses a 32-bit task with `cpp -m32`, which needs the i386 libc headers
# (gcc-multilib / libc6-dev-i386; fm-tools lists gcc-multilib for CPAchecker). Without root they
# are unpacked from the distribution's package; validate.sh puts them on C_INCLUDE_PATH.
if ! echo '#include <pthread.h>' | cpp -m32 -o /dev/null - 2>/dev/null && [ ! -d "$MULTILIB_DIR" ]; then
    rm -rf multilib.tmp && mkdir multilib.tmp
    (cd multilib.tmp && apt-get download libc6-dev-i386 >/dev/null)
    dpkg-deb -x multilib.tmp/libc6-dev-i386_*.deb multilib.tmp/root
    mkdir -p "$MULTILIB_DIR" && mv multilib.tmp/root/usr/include/x86_64-linux-gnu "$MULTILIB_DIR/"
    rm -rf multilib.tmp
fi
if ! echo '#include <pthread.h>' | C_INCLUDE_PATH="$MULTILIB_DIR/x86_64-linux-gnu:/usr/include/x86_64-linux-gnu" \
        cpp -m32 -o /dev/null - 2>/dev/null; then
    echo "warning: cpp -m32 still fails; CPAchecker cannot preprocess 32-bit tasks that include libc headers" >&2
fi

fetch_zip "$CPACHECKER_DIR" "$CPACHECKER_URL" "$CPACHECKER_MD5"
fetch_zip "$UAUTOMIZER_CORRECTNESS_DIR" "$UAUTOMIZER_CORRECTNESS_URL" "$UAUTOMIZER_CORRECTNESS_MD5"
fetch_zip "$UAUTOMIZER_VIOLATION_DIR" "$UAUTOMIZER_VIOLATION_URL" "$UAUTOMIZER_VIOLATION_MD5"

echo "target:                 $VALIDATION_COMPETITION"
echo "java:                   $("$JRE_DIR/bin/java" -version 2>&1 | head -1)"
echo "cpachecker:             $CPACHECKER_DIR"
echo "uautomizer correctness: $UAUTOMIZER_CORRECTNESS_DIR"
echo "uautomizer violation:   $UAUTOMIZER_VIOLATION_DIR"
echo "DONE"
