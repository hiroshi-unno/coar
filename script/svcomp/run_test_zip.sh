#!/bin/bash

# strict mode
set -euo pipefail
IFS=$'\n\t'

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PROJECT_ROOT=$(cd "$SCRIPT_DIR/../.." && pwd)

cd "$PROJECT_ROOT"

echo "Updating submodules..."
git submodule update script/llvm2kittel_route/llvm2kittel/

echo "Build containers..."
docker build -t coar:latest .
docker build -f script/svcomp/Dockerfile -t coar:svcomp .

# zip command run in 'add' mode.
# Then we use mv command to completely replace old zip archive by newly created one.
echo "Creating self-contained zip archive..."
docker run --rm -v "$SCRIPT_DIR:/output" -w /opt coar:svcomp zip -q -r /output/coar_tmp.zip coar
mv -f "$SCRIPT_DIR/coar_tmp.zip" "$SCRIPT_DIR/coar.zip"

echo "Building test container for zip file..."
docker build -f script/svcomp/test_zip.Dockerfile -t coar:svcomp-zip-tester .

echo "Invoking smoketest.sh in container..."
docker run --rm coar:svcomp-zip-tester ./smoketest.sh

