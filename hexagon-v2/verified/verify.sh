#!/bin/sh
# Run from a fresh unpacked copy with Lean 4.36.0 and Python 3.11 or later.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1
if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS >/dev/null
else
    shasum -a 256 -c SHA256SUMS >/dev/null
fi
echo "All distributed file checksums match."
with_export=0
if [ "${1-}" = --export ]; then
    with_export=1
    shift
fi
case "${1-}" in
    --files-only) [ "$#" -eq 1 ] && [ "$with_export" -eq 0 ] || exit 2
        exec python3 -B scripts/evidence.py ;;
    --from-source) shift
        # Only external dependencies are Lake targets. All proof modules use the driver below.
        lake --no-cache build $(sed 's/^/+/' audit/direct-imports.txt) ;;
    --offline) shift
        case " $* " in *" --deps "*) ;; *)
            echo "Use --offline --deps PATHS with the external library roots." >&2
            exit 2 ;;
        esac ;;
    --out|"") lake exe cache get $(cat audit/direct-imports.txt) ;;
    *) echo "Usage: ./verify.sh [--export] [--from-source | --offline --deps PATHS [--toolchain DIR]] [--out DIR]" >&2
       echo "       ./verify.sh --files-only" >&2
       exit 2 ;;
esac
python3 -B scripts/rebuild.py "$@"
python3 -B scripts/client.py "$@"
python3 -B scripts/verify.py "$@"
if [ "$with_export" -eq 1 ]; then
    python3 -B scripts/export.py "$@"
fi
