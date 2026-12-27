# Reproducing the comparison checks

Use fresh unpacked copies of the complete v2 release and the comparison sources. Inspect both distributions and check their published inventories when available. Use a clean POSIX environment with no inherited Lean, Lake or Elan overrides, a UTF-8 locale, Python 3.11 or later, Git, `sha256sum` or `shasum`, and the pinned Lean 4.36.0 installation with `lean` and `leanchecker`. The compiler commit is specified in v2’s `scripts/common.py` line 15. Keep the nine Git checkouts at the revisions in v2's `lake-manifest.json`. Here the eight companion packages are under mathlib's `.lake/packages` with their manifest names. For a separate directory add `--packages /absolute/path/to/packages` to the library command.

Run the commands in one shell. Set absolute paths without the search-path separator. Choose an output path outside the input trees that does not yet exist. Leave the directory creation to the driver. Run one job at a time. Allow many hours and space for the toolchain, library, both project builds, logs and any proof export. See v2's `VERIFICATION.md` section 2 for the baseline costs.

```sh
set -eu
V=/absolute/path/to/verified
C=/absolute/path/to/comparisons
M=/absolute/path/to/mathlib
O=/absolute/path/to/new-comparison-run
cd "$V"
./verify.sh --files-only
T="$(lean --print-prefix)"
python3 -B scripts/library.py --toolchain "$T" --mathlib "$M" \
  --out .verification/library
L="$V/.verification/library/lib"
./verify.sh --offline --toolchain "$T" --deps "$L" --out .verification/run
P="$V/.verification/run/lib"
set -- --verified "$V" --tool "$T/bin" --project "$P" --library "$L" --out "$O"
python3 -B "$C/validate.py" "$@"
```

`./verify.sh --files-only` checks the distributed v2 records. Only the later commands build and replay proofs. The offline build uses the complete standalone library. Keep both local `lib` directories and their sibling `evidence` directories together. A dependency cache limited to v2's earlier imports omits modules used here. To claim identical library bytes, require `cmp .verification/library/evidence/binaries.sha256 provenance/external-binaries.sha256` to succeed and `different` to be zero in `.verification/library/evidence/environment.json`. Record platform differences separately.

`validate.py` builds the extension, audits the combined import and replays `SupplementChecks`. The helper file `rebuild.py` has no standalone command. After an interrupted validation, preserve the failed attempt and use a new output path. Require exit zero and the final `PASS fresh kernel replay and final object check`. Preserve the console output and exit status outside the new output directory. Inspect `$O/signatures.log`, the defining source files and the graph results in `$O/constants.tsv.gz`. A type transcript and permitted axiom sets do not establish correspondence to the article.

For the optional four export checks, only after successful validation, keep the same shell arguments, inputs and output directory. The system must provide `gzip` and allow the readers to open pipes through `/dev/fd/N` and `/dev/stdin`. The pinned installation must also supply `LeanExport.Basic`, `nanoda_bin`, `leanchecker-paranoid` and `lean4lean`.

```sh
python3 -B "$C/check_export.py" "$@"
```

Require exit zero and `PASS all four checks`. Keep `$O/export`, the transcript and the tool identities. Record which validators ran and which printed `Confirmed prior PASS`. Use a fresh validation and export for changed inputs. v2's own `--export` checks its baseline alone. It is optional here. Neither a replay log nor three successful validators count as four completed export checks.
