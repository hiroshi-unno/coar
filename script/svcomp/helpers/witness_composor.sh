#! /bin/bash
# Wrapper for invoking WitnessComposor

set -euo pipefail

COAR_ROOT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
python3 "${COAR_ROOT_DIR}/bin/WitnessComposor/main.py" "$@"
