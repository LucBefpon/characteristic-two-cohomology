# Reproducing and interpreting the verification

The two questions to check separately are whether the proof terms pass the kernel and whether the formal statements express the mathematics in the article. This guide covers the first question and the mechanical part of the second. The [mathematical review](review/README.md) explains the interpretations, limitations and remaining comparisons.

## 1. Inspect the distributed evidence

From the directory containing `verify.sh`, run

```sh
./verify.sh --files-only
```

This needs a POSIX system, Python 3.11 or later with a UTF-8 locale, and `sha256sum` or `shasum`. It uses a temporary directory for decompressed logs. [The driver](verify.sh) checks [SHA256SUMS](SHA256SUMS). [The evidence reader](scripts/evidence.py) also checks the nested inventories, source layers, imports, ordered commands, statuses, compiler outputs, pinned dependency hashes, theorem origins and proof-checker summaries. It reconstructs the axiom graph results and statement links from the recorded output. It reads the saved record of the comparison with the proof stream. The stream itself is regenerated only in the export procedure.

No code in this mode invokes a compiler or kernel. The checks establish internal consistency relative to the distributed files. Verify the archive digest through a trusted channel before relying on them.

With an exact copy of the article, use

```sh
python3 -B scripts/clauses.py --manuscript /path/to/cohomology.tex --pdf /path/to/cohomology.pdf
python3 -B scripts/reader.py | cmp - review/Index.md
```

The first command accepts either reference file independently. It checks the revision before comparing [the blocks and labels](review/numbered.tsv), [additional excerpts](review/additional.tsv) or [printed destinations](provenance/printed.tsv). The PDF procedure is specific to the fixed PDF. It checks the physical page tree against the page names and statement destinations. It neither runs TeX nor interprets mathematical formulas. The second command recreates the human-readable index using the recorded Lean transcripts.

## 2. Rebuild and replay

Use a fresh unpacked tree, a writable filesystem, Git and [Lean 4.36.0](lean-toolchain). All project commands run from the package root. The source files and logs use UTF-8. On the reference host the toolchain provides `lean`, `lake`, `leanchecker`, `nanoda_bin`, `leanchecker-paranoid` and `lean4lean` under a single `bin` directory. The last three are needed for the export check. The [environment](verification/environment.json) records platform, compiler version, executable digests and Python version. The Lean binary and core libraries are bootstrap inputs.

### Offline with the pinned dependency sources

This route reproduces the dependency comparison and can use the freshly built objects directly. Start with the nine Git checkouts in [lake-manifest.json](lake-manifest.json) at their exact revisions. The eight directories beside mathlib must have the package names from the manifest. An existing mathlib checkout with those eight under its `.lake/packages` works by omitting `--packages`. The scripts make no changes to those checkouts.

```sh
./verify.sh --files-only
toolchain="$(lean --print-prefix)"
python3 -B scripts/library.py --toolchain "$toolchain" \
  --mathlib /path/to/mathlib --packages /path/to/packages \
  --out .verification/library
./verify.sh --export --offline --toolchain "$toolchain" \
  --deps "$PWD/.verification/library/lib" --out .verification/run
```

[The library builder](scripts/library.py) checks the revisions and hashes of the 3,886 inputs, then compiles them in [the recorded order](provenance/library-order.txt) with only the fresh library output and the Lean installation on its search path. Its ledger uses `LIB` for the absolute output root. It compares all five output kinds per module, records any differences and leaves its own logs under `.verification/library/evidence`. For byte reproduction check that `different` in its `environment.json` is zero. A different architecture or build of the compiler can affect object bytes.

The recorded project build used a separate, pre-existing dependency-only cache. The independent source rebuild reproduced all 19,430 files in it byte for byte. There were no project objects on that search path. The [import summary](verification/audit/imports.json) and [binary digests](verification/audit/library.sha256) identify 2,550 imported modules from the cache, all 12,750 associated files, and a further 1,721 modules from the toolchain. The [dependency ledger](verification/library/build.tsv) covers the entire pinned external cache, including files outside that subset.

If a verified dependency cache is already available, omit `library.py` and use `--deps` with one absolute directory or a colon-separated list of object directories. Each must contain module roots such as `Mathlib`, with no project modules and no duplicate imports. The offline option uses the supplied objects. It does not fetch their sources. The audit records differences from the reference binary inventory. An untrusted cache should be rebuilt independently.

### Via Lake

Without an existing cache, these are alternative invocations for separate fresh copies.

```sh
./verify.sh --export
./verify.sh --export --from-source --out .verification/second
```

The first uses Lake and the mathlib cache for the [direct external imports](audit/direct-imports.txt). The second asks Lake to compile the external targets with `--no-cache`. They require access to the pinned checkouts and may use the network. The recorded procedure was offline. These network acquisition routes have not been exercised for this distribution. Only the project drivers handle the two proof source roots. Running the default Lake build alone omits the manuscript-specific modules.

### Costs and preservation

The default project output is `.verification/run`. A build refuses to reuse an existing output directory. Run one job at a time. When supplied, `--export` comes first. Without this flag the main build, all-constant checks, named checks and fresh kernel replay still run. The export check can then be added without rebuilding, using the same options, dependency objects, search path and directory. For the offline example above, the additional command is

```sh
python3 -B scripts/export.py --toolchain "$toolchain" \
  --deps "$PWD/.verification/library/lib" --out .verification/run
```

The compiler drivers use file locks and run one process at a time. The project uses `-j1 -DwarningAsError=true`. The separate dependency build uses `-j2` within one compiler process. On the reference host the two project builds together took about 7 hours 38 minutes and the fresh replay took about 69 minutes. The external rebuild, signature checks and export validators take additional time. The dependency objects used 2.9 GiB, the project objects 3.3 GiB and the uncompressed proof stream 3.2 GiB. Allow further working space for verifier processes, temporary files, checkouts and the toolchain. The library builder checks for more than 7 GiB free at startup. The export stage requires more than 10 GiB free **after** the project build. Lake downloads, checkouts and caches can require additional space.

Failures leave the local build or the unique audit attempt directory available for diagnosis. A completed audit or export moves its hashed evidence into the run directory and removes only its own scratch files. The large proof stream and uncompressed graph are temporary. The [recording code](scripts/record.py) retains their hashes, commands and byte counts. The graph is also retained compressed. Prior attempts, source files, checkouts and caches are never cleaned by the project drivers.

## 3. What the procedures check

### Source, compiler and import checks

[The first driver](scripts/rebuild.py) starts with an empty object directory and builds all files reached from [Expanded](src/Expanded.lean). [The second](scripts/client.py) validates the first-stage objects, starts with zero manuscript objects and extends the same directory up to [Verification](client/Verification.lean). Each module has one compiler command, return code, elapsed time and SHA-256 digests of the object and compiler output. See the [first ledger](verification/build.tsv), [second ledger](verification/client.tsv) and [source history](ORIGINS.md). The raw compiler logs retain output from non-silent commands. The generated local search path is deliberately absent from the distribution.

[The layout checks](scripts/layout.py) compare the source import closures, exact output paths and file digests. The audit also checks the modules and their imports against the loaded environment. Earlier check-only files are included. Forbidden-token scans after stripping strings and comments are a hygiene measure. They cannot prove soundness.

### Axiom audit

1. [All.lean](audit/All.lean) enumerates constant records by their defining project modules, including private and generated names. It rejects project axioms. It runs Lean's `collectAxioms` on every record and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
2. [Walk.lean](audit/Walk.lean) loads the combined import independently, compares header records to kernel declarations and follows references from every project name. It includes theorem and opaque bodies as well as types. It separately records inductive, constructor, recursor, reduction-rule and quotient-package links. The [graph](verification/audit/graph.tsv.gz) retains structured names, distinguishing numeric components from strings.
3. [The graph check](scripts/inspection.py) computes reachability back from each axiom, including paths through cycles. It rejects a nonpermitted axiom anywhere in this closure. It requires every dependency reported by Lean to be present. It separately checks every safe total project declaration for any path to unsafe or partial code. [Per-module coverage](verification/audit/coverage.tsv) includes modules without declarations. [Per-record sets](verification/audit/constants.tsv.gz) retain both answers. A repeated header record is checked against the merged constant and counted once in the distinct-name totals.
4. [Statements](audit/Statements.lean), [Numbered](audit/Numbered.lean), [Additional](audit/Additional.lean), [Named](audit/Named.lean) and [Client](audit/Client.lean) print explicit types or definitions and named axiom reports. The [source inventory](scripts/signatures.py) also checks named PhaseTwo declarations against defining modules. Anonymous, private and generated declarations are covered by the module walk even if there is no ordinary name available to print.
5. [Types.lean](audit/Types.lean) follows only the statement dependencies within the project for the 15 main theorem roots. It follows types, ordinary definitions and constructors, omitting theorem proofs and opaque implementation bodies. [The clause audit](scripts/clauses.py) verifies paths to each indexed definition from both its own theorem and the combined theorem. See [the resulting paths](verification/audit/type-paths.tsv).

**Why two axiom columns?** In Lean 4.36, `Lean/Util/CollectAxioms.lean` caches imported sets and inserts an empty sentinel during traversal of cyclic references. In this run the graph detects additional name/axiom pairs. The [difference table](verification/audit/additional-paths.tsv) lists a path for each and identifies the reference kinds. The [summary](verification/audit/axioms.log) counts them. The graph supplies the conservative dependency sets used here. This is a statement about syntactic dependencies. It does not assert that each axiom is logically necessary for the theorem or that the cached collector is a kernel check.

### Results of the dependency checks

The full import has 11,024 modules, including 6,753 from this project. Of the project modules, 205 introduce no constant. There are 96,896 project constant records, with 128 repeated entries. The 96,768 distinct names consist of 96,647 safe total declarations and 121 compiler-generated helpers. The logical declarations include 74,061 distinct theorems. The helpers comprise 108 partial recursion implementations suffixed `._unsafe_rec` and 13 unsafe implementations suffixed `.ctorIdx._impl`.

| Axiom | Logical project names with a path | Extra name/axiom pairs relative to the cached reports, all project names |
| --- | ---: | ---: |
| `Classical.choice` | 75,167 | 55 |
| `Quot.sound` | 90,479 | 7 |
| `propext` | 92,723 | 7 |

All 69 additional pairs across 55 names have paths using only types, bodies and links from inductive types to their constructors. None requires the extra links for recursor rules or quotient packages. For example, [BigCell](src/CharTwo/SymbolBigCell.lean#L22) reaches `Classical.choice` through `BigCell.mk`, `SumLaw.restrict_split`, `eig_splitPart` and `Classical.propDecidable`. Two definitions in the main statement transcript, [NormalGorensteinDomain](src/CharTwo/DerivedProperties.lean#L16) and [SchemeCover](src/PhaseTwo/DerivedCoverDef.lean#L24), each gain `Classical.choice`. The cached and graph sets agree for all 15 main theorem roots and for all 175 distinct theorem names in the numbered and supplementary inventories. The union is exactly the three permitted axioms in each analysis. No project axiom occurs.

The [main statement transcript](verification/audit/Statements.log) contains 15 theorem types and 150 definitions. The [paths](verification/audit/type-paths.tsv) record both routes for each of 219 clause/definition pairs in a traversal of 3,039 project names. The [numbered](verification/audit/Numbered.log) and [additional](verification/audit/Additional.log) transcripts contain 126 and 50 named theorem checks respectively, with one shared name.

### Fresh replay and export

The [fresh command](verification/audit/commands.json) is `leanchecker --fresh --verbose Verification`. In the pinned toolchain, `LeanChecker.lean` loads the full import, creates an empty kernel environment and replays the merged constant map. `Lean/Replay.lean` rechecks safe total declarations, regenerates constructors and recursors when replaying inductives and compares their data. This procedure skips unsafe and partial code. [The isolated compiler helpers](verification/audit/compiler-generated.tsv) have checked parent names and are unreachable from logical project declarations. There are no user-written unsafe proofs in the project.

[Export.lean](audit/Export.lean) takes all distinct safe total project declarations as roots. [The seed check](scripts/proofs.py) compares the [structured inventory](verification/export/seeds.tsv.gz) with the module audit, requires bodies for theorems, definitions and opaque declarations, and checks the exact axiom list in the export. [The expression reader](scripts/terms.py) independently traverses the serialized syntax, reconstructs constant references and propagates axiom sets. It compares the logical closure edge by edge with the native walk. [The saved comparison](verification/export/expressions.json) records the counts, canonical graph digest and stream digest. Parsing the terms is separate from checking their types.

The export contains 3,394,994,052 bytes, SHA-256 `92880f4f356571267c0f8df2b4a7b69951eaad90f0b06b3a109f978d7b8a94b0`. It reaches 144,605 declarations in 140,775 records, including the external dependencies of the 96,647 project roots. The comparison of 61,043,004 serialized expressions matches 7,535,287 direct references and 72,769 additional package links. For every logical project declaration, the axiom set computed from the export agrees with the independent walk. The larger graph totals in [the audit summary](verification/audit/axioms.log) include nonlogical compiler helpers and their dependencies.

Four processes read the same proof bytes in sequence. The audit compares the stream SHA-256 after each run.

| Command or executable | Check |
| --- | --- |
| `nanoda_bin audit/nanoda.json` | Reads standard input, enforces the axiom list, reports the constant count and prints all 15 requested main theorem declarations |
| `leanchecker --from-export` | Lean kernel check of the exported declarations |
| `leanchecker-paranoid --from-export` | Additional kernel validation of the export |
| `lean4lean --import` | Lean4Lean check of declaration blocks, counting the four quotient records as one primitive package |

The [export commands](verification/export/commands.json), [inventory](verification/export/inventory.json), [summary](verification/export/summary.log) and [executable digests](verification/export/tools.sha256) distinguish constant counts from record counts. The [ordinary](verification/export/leanchecker.log) and [paranoid](verification/export/leanchecker-paranoid.log) Lean checks print the same success string. Their executable digests and command records differ. They share implementation ancestry. All four depend on the same exported representation. The fresh replay independently uses the built objects. These checks address different failure modes and still rely on the tooling and execution environment.

All four commands exited successfully. [Nanoda](verification/export/nanoda_bin.log) reports 144,605 declarations and no errors. [Lean4Lean](verification/export/lean4lean.log) reports 140,772 checks, three fewer than the 140,775 declaration records for the quotient-package reason above. Export, expression comparison, checker runs and final rechecks took about 4 hours 28 minutes in total. The stream and intermediate files were removed after all post-checks passed.

## 4. Repack an unchanged copy

```sh
python3 -B scripts/archive.py ../copy.tar.gz
```

[The archive driver](scripts/archive.py) reads the distribution manifest, verifies the files and writes a new deterministic tar archive with fixed metadata and an adjacent digest. It excludes local caches and new runs. The byte-for-byte repack test uses the same Python and compression implementation. Rebuilding the proofs produces new timestamps and timings, and binary hashes can vary across platforms.
