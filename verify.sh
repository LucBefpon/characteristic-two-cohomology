#!/bin/sh
# Run from a fresh checkout with the pinned Lean toolchain and Git available.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS > /dev/null
else
    shasum -a 256 -c SHA256SUMS > /dev/null
fi
echo "Release file checksums match."
export MATHLIB_NO_CACHE_ON_UPDATE=1
case "$#" in
    0) lake exe cache get $(cat audit/direct-imports.txt) ;;
    1) [ "$1" = --from-source ] || { echo 'Usage: ./verify.sh [--from-source]' >&2; exit 2; } ;;
    *) echo 'Usage: ./verify.sh [--from-source]' >&2; exit 2 ;;
esac
lake build --no-cache Cohomology
lake env lean -DwarningAsError=true audit/Statements.lean
lake env lean -DwarningAsError=true audit/All.lean
lake env leanchecker --fresh Cohomology
