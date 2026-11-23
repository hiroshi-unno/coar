# The validator releases setup.sh installs and validate.sh runs: the one place to edit when a
# competition's validators change. Sourced by both scripts.
#
# Source: fm-tools, data/{cpachecker,uautomizer}.yml, read at its commit 91acb17 (2026-08-06).
#   - CPAchecker is registered for SV-COMP 2027 there. It uses 4.2.2 for "Validation of
#     Correctness Witnesses v2" and "Validation of Violation Witnesses", and 4.0 for correctness
#     witnesses v1 (GraphML).
#   - UAutomizer has no SV-COMP 2027 entry yet; svcomp26 is its newest. It ships correctness and
#     violation validation as two different Zenodo records.
# For each tool, pick the version fm-tools lists for the competition's validation track, then
# copy the Zenodo record, the file's md5 and its benchexec_toolinfo_options (validate.sh passes
# the same ones).

VALIDATION_COMPETITION="SV-COMP 2027 (CPAchecker); SV-COMP 2026 (UAutomizer, pending its 2027 entry)"

JRE_MAJOR=21   # both releases require openjdk-21

CPACHECKER_VERSION="4.2.2"
CPACHECKER_URL="https://zenodo.org/api/records/17777566/files/CPAchecker-4.2.2-unix.zip/content"
CPACHECKER_MD5="5be4e626a60e0a0c07a454ccd1f1687d"

UAUTOMIZER_CORRECTNESS_VERSION="svcomp26-correctness"
UAUTOMIZER_CORRECTNESS_URL="https://zenodo.org/api/records/17735224/files/uautomizer.zip/content"
UAUTOMIZER_CORRECTNESS_MD5="03755e11edbea9efb6de954970f014a6"

UAUTOMIZER_VIOLATION_VERSION="svcomp26-violation"
UAUTOMIZER_VIOLATION_URL="https://zenodo.org/api/records/17749227/files/uautomizer.zip/content"
UAUTOMIZER_VIOLATION_MD5="108a137c48a851958b2c14739bb069e1"

# Install directories are named by version, so a version change installs afresh rather than
# reusing an older release that happens to sit under the same name.
TOOLS_DIR="${WITNESS_TOOLS_DIR:-$HOME/.cache/coar-witness-validation}"
CPACHECKER_DIR="${TOOLS_DIR}/cpachecker-${CPACHECKER_VERSION}"
UAUTOMIZER_CORRECTNESS_DIR="${TOOLS_DIR}/uautomizer-${UAUTOMIZER_CORRECTNESS_VERSION}"
UAUTOMIZER_VIOLATION_DIR="${TOOLS_DIR}/uautomizer-${UAUTOMIZER_VIOLATION_VERSION}"
JRE_DIR="${TOOLS_DIR}/jre-${JRE_MAJOR}"
MULTILIB_DIR="${TOOLS_DIR}/multilib-i386"   # i386 libc headers, only when the system lacks them
