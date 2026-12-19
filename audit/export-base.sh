#!/bin/sh
# Optional historical base check. Run after building the library.
set -eu
cd "$(dirname "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH
dir=.lake/base-export
mkdir -p "$dir/CharTwo/Audit" .lake/build/lib/lean/CharTwo/Audit
cp audit/Statements.lean "$dir/CharTwo/Audit/Statements.lean"
lake env lean -DwarningAsError=true -R "$dir" \
  -o .lake/build/lib/lean/CharTwo/Audit/Statements.olean "$dir/CharTwo/Audit/Statements.lean"
lake env lean --run audit/Export.lean "$dir/seeds.tsv" > "$dir/proof.ndjson"
lake env nanoda_bin audit/nanoda.json < "$dir/proof.ndjson"
lake env leanchecker --from-export "$dir/proof.ndjson"
lake env leanchecker-paranoid --from-export "$dir/proof.ndjson"
lake env lean4lean --import "$dir/proof.ndjson"
