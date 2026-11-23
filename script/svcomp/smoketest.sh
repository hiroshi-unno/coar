#!/bin/bash

# strict mode
set -euo pipefail
IFS=$'\n\t'

PROJECT_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

python3 "${PROJECT_ROOT}/helpers/run_all.py" "$@"