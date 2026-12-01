#!/bin/sh
set -eu
cd "$(dirname "$0")"

lean --version
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
