#!/bin/bash
# Conversion from a Docker image to an Apptainer image and functional testing of the converted image

# strict mode
set -euo pipefail
IFS=$'\n\t'

SCRIPT_DIR="$(cd $(dirname "${BASH_SOURCE[0]}") && pwd)/.."
# If the path contains “..”, Apptainer binding will not work correctly
REPO_ROOT_DIR=$(cd "$SCRIPT_DIR/../.." && pwd)

# Convert existing docker image into apptainer image
sif_filepath="$SCRIPT_DIR/coar.sif"
apptainer build -F $sif_filepath docker-daemon://coar:svcomp

# test for solver command in apptainer image
echo "Test of \`solver --name\`..."
apptainer exec $sif_filepath solver --name

echo "Test for termination category..."
apptainer exec --writable-tmpfs -C \
    --bind $SCRIPT_DIR:$SCRIPT_DIR \
    $sif_filepath \
    solver --timeout=60 --category=C \
    $SCRIPT_DIR/benchmarks/termination/hoge-1.c 2> /dev/null
printf "\n"

echo "Test for memory-safety category..."
apptainer exec --writable-tmpfs -C \
    --bind $SCRIPT_DIR:$SCRIPT_DIR \
    $sif_filepath \
    solver --timeout=60 --category=C \
    $SCRIPT_DIR/benchmarks/memory-safety/fuga-1.c 2> /dev/null
printf "\n"

# echo "Test for different user and working directory..."
# apptainer exec --writable-tmpfs -C -u --fakeroot \
#     --bind $REPO_ROOT_DIR/benchmarks/upstream/term-comp:$REPO_ROOT_DIR/benchmarks/upstream/term-comp \
#     $sif_filepath \
#     su -s /bin/bash -c "cd .. && echo \"pwd: \$(pwd)\" && echo \"whoami: \$(whoami)\" && solver --timeout=60 --category=Integer_Transition_Systems \
#     $REPO_ROOT_DIR/benchmarks/upstream/term-comp/Integer_Transition_Systems/From_AProVE_2014/Velroyen08-alternDiv.jar-obl-8.smt2" testuser
