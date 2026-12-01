#!/bin/sh
set -eu
cd "$(dirname "$0")"

lean --version
lake --wfail build
lake env lean -DwarningAsError=true tests/Examples.lean
lake env lean -DwarningAsError=true tests/Axioms.lean
