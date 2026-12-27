# Reproducing the geometric applications

Use the four sibling directories `verified`, `comparisons`, `examples` and `applications` from the same revision of `hexagon-v2`. First follow the [comparison instructions](../comparisons/REPRODUCE.md) through the successful run of `validate.py`. Keep the same clean shell, Lean 4.36.0 toolchain, Python 3.11 or later, and absolute paths. Keep the entire local comparison output `$O` and both local library directories with their adjacent evidence. The distributed records omit compiled objects and cannot substitute for these builds.

Set `AOUT` to a new path outside the input and build trees, with an existing parent. Use paths without the search-path separator.

```sh
set -eu
AOUT=/absolute/path/to/new-applications-run
python3 -B "$C/../applications/verify.py" \
  --tool "$T/bin" --comparison "$O" --project "$P" --library "$L" --out "$AOUT"
```

The [driver](verify.py) checks the earlier comparison receipt, builds three [example modules](../examples/) and the [108 listed modules](ORDER.txt), then runs a [separate audit](Audit.lean). The three example sources must match the earlier record. The 108 include the import file `GeometricApplications.lean`. The driver checks the dependencies, runs `leanchecker --fresh --verbose GeometricApplications` and rechecks both the new build and the earlier inputs. Require exit status zero and the final success message. Preserve the local output and transcript. Use a fresh directory for each attempt.

## Reading the records

* [Build transcript](evidence/status.log), [replay](evidence/replay.log) and [module ledger](evidence/checked.json). Each ledger row records the module and SHA-256 digests of its source, object and compiler log. The release includes the compiler logs in `evidence/logs/` and omits the generated objects. Object hashes can depend on the environment.
* [Axiom and dependency checks](evidence/axioms.log), [module counts](evidence/coverage.tsv) and [compiler auxiliaries](evidence/compiler-generated.tsv). The 1,135 distinct names include 1,133 logical roots and two compiler-generated auxiliaries. The 988 theorem constants include generated declarations. These counts do not measure the number of results in the article. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
* The [audit](evidence/audit.tsv) accompanies the compressed [constant inventory](evidence/constants.tsv.gz) and [dependency graph](evidence/graph.tsv.gz). The latter two decompress to the local files `constants.tsv` and `walk.tsv`. The repository inventory covers the distributed files.

The fresh replay concerns the import closure of `GeometricApplications`. The [four comparison export checks](../comparisons/) concern a different root, `SupplementChecks`. No four-validator export is claimed for the examples or these applications. Lean checks the stated formal models. Relating them to the conventions and hypotheses in a mathematical application still requires review.
