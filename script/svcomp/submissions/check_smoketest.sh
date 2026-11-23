#!/bin/bash
# Runs a tool archive's smoketest.sh the way the FM-Tools merge-request CI does (job `smoke-test` of
# fm-tools/ci/.gitlab-ci.yml, which calls `fm-weck smoke-test --gitlab-ci-mode`): in a bare Ubuntu
# container, the version's required_ubuntu_packages installed with apt, then ./smoketest.sh in the
# archive's root directory; success is exit status 0.  The CI takes the tool version of the
# participation in the year its YEAR variable names (2026 as of 2026-10-16), so a version added for a
# later year is not checked there; this script checks it for any year.
#
#   check_smoketest.sh [--image IMAGE] --zip ARCHIVE.zip --packages "PKG ..."
#       the archive as it would be published (before it has a DOI): unpacked in the container and its
#       smoketest.sh run, with the given apt packages installed first
#   check_smoketest.sh [--image IMAGE] --yml FMTOOLS_DATA.yml [--year YEAR]
#       what the CI runs, for YEAR (default 2027): fm-weck selects the version of that year's
#       participation, downloads its archive by DOI and runs its smoketest.sh
#
# IMAGE defaults to docker.io/ubuntu:24.04, the CI's image; docker.io/ubuntu:26.04 is the competition's
# system.  The container gets 2 CPUs and 8 GB and is removed afterwards.  Ends with a line
# `RESULT pass` or `RESULT fail (status N)`.

set -euo pipefail

image="docker.io/ubuntu:24.04"
zip=""
packages=""
yml=""
year="2027"
while (( $# > 0 )); do
    case $1 in
        --image ) image="$2"; shift 2 ;;
        --zip ) zip=$(realpath -- "$2"); shift 2 ;;
        --packages ) packages="$2"; shift 2 ;;
        --yml ) yml=$(realpath -- "$2"); shift 2 ;;
        --year ) year="$2"; shift 2 ;;
        * ) echo "unknown argument: $1" >&2; exit 2 ;;
    esac
done
if [[ -n "$zip" && -n "$yml" ]] || [[ -z "$zip" && -z "$yml" ]]; then
    echo "give exactly one of --zip and --yml" >&2
    exit 2
fi

common_setup='set -eu
export DEBIAN_FRONTEND=noninteractive TZ=Europe/Berlin
apt-get update -qq'

status=0
if [[ -n "$zip" ]]; then
    # As fm-weck's GitLab-CI mode: the packages installed with apt, then ./smoketest.sh run in the
    # archive's single root directory.
    docker run --rm --cpus=2 --memory=8g -v "$zip":/input/archive.zip:ro "$image" bash -c "
$common_setup
apt-get install -y -qq --no-install-recommends unzip > /dev/null
# As fm-weck does (apt install -y): with the recommended packages.
apt-get install -y -qq $packages > /dev/null
mkdir -p /work && cd /work && unzip -q /input/archive.zip
roots=\$(ls -A /work)
if [ \$(echo \"\$roots\" | wc -l) -ne 1 ]; then echo 'the archive has more than one root entry:' \$roots; exit 3; fi
cd \"/work/\$roots\"
test -x smoketest.sh || { echo 'smoketest.sh missing or not executable'; exit 3; }
test -s smoketest.sh || { echo 'smoketest.sh is empty'; exit 3; }
./smoketest.sh
" || status=$?
else
    # What the CI runs, with the year given.
    docker run --rm --cpus=2 --memory=8g -v "$yml":/input/tool.yml:ro "$image" bash -c "
$common_setup
apt-get install -y -qq --no-install-recommends git python3 python3-pip python3-venv python-is-python3 pipx ca-certificates > /dev/null
export PATH=\"\$HOME/.local/bin:\$PATH\"
pipx install -q 'fm-weck>=1.5.3' > /dev/null
mkdir -p /work/data && cp /input/tool.yml /work/data/$(basename -- "$yml") && cd /work
fm-weck smoke-test --gitlab-ci-mode --competition-year $year data/$(basename -- "$yml")
" || status=$?
fi

if [[ $status -eq 0 ]]; then
    echo "RESULT pass"
else
    echo "RESULT fail (status $status)"
fi
exit "$status"
