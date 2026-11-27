#!/bin/sh
set -eu

lean --version
for source in B2Min.lean B2Heart.lean B2Proj.lean B2Step.lean B2Chain.lean
do
    printf 'Checking %s\n' "$source"
    lean "$source"
done
