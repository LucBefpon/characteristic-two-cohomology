# The cohomology ring of the first Frobenius kernel in characteristic two

**Lean verification candidate for Lucas Wolff's Hexagon edition 2612.04230v2.** This is an unpublished, source-only distribution with verification records. It covers the expanded formalization, including the earlier research checkpoint.

The main entry point is [PhaseTwo.Manuscript.main](client/PhaseTwo/ManuscriptArticle.lean#L73). Its ground-field part gives A and the factorization in Corollary 7.5 over arbitrary characteristic-two fields, including imperfect fields, and the absolute (4)–(6) equivalence in D. Its geometric part gives B, C, D and the associated refinements over algebraically closed fields of characteristic two. The [combined statement](client/PhaseTwo/ManuscriptArticle.lean#L64) keeps the field assumptions separate.

## Recorded verification

Both clean project builds passed for all **6,753 modules**. The [fresh kernel replay](verification/audit/summary.log) succeeded on the combined import. The [all-constant audit](verification/audit/axioms.log) covers 96,768 distinct project names and found only `propext`, `Classical.choice` and `Quot.sound`. It records [69 additional dependency paths](verification/audit/additional-paths.tsv) beyond the cached reports. The permitted axiom set is unchanged.

[Four export checks](verification/export/summary.log) passed on the same bytes. The [independent expression traversal](verification/export/expressions.json) agreed with the native dependency graph for all 96,647 logical roots. The [standalone library rebuild](verification/library/environment.json) reproduced all 19,430 binary files in the pinned dependency cache.

## Find a statement

* Start with the [mathematical assessment and outstanding comparisons](review/README.md). It gives the scope of the result, including the coordinate and representation conventions.
* Use the [index by clause, PDF page and TeX line](review/Index.md) to inspect the actual elaborated signatures, definitions and proof sources. It covers 73 main clause rows, all 64 numbered or lettered statements and 18 selected additional passages.
* The detailed comparisons are [A, B and Corollary 7.5](review/AB.md), [C](review/C.md) and [D](review/D.md). The [source history](ORIGINS.md) distinguishes the public baseline, later layers and manuscript-specific proofs.
* Read [the verification guide](VERIFICATION.md) for the audit procedure, differences between axiom collectors, commands, resource requirements and trust boundaries.

The mathematical correspondence was reviewed separately from proof checking. The package does not claim that every step of the published arguments, every unnumbered observation or every comparison with other definitions has been formalized.

## Reproduce the checks

Use a fresh unpacked directory on a POSIX system with Python 3.11 or later and a SHA-256 utility (`sha256sum` or `shasum`). To verify the distributed files and recompute the summaries from the records, run

```sh
./verify.sh --files-only
```

This mode uses no network, Lean installation or compiled project objects. It checks the records only. To redo the proofs, install [the pinned Lean 4.36.0 toolchain](lean-toolchain) with Lake and Git. With network access to the pinned dependencies and the mathlib cache, run

```sh
./verify.sh --export
```

This requests a clean local build, every axiom check, fresh kernel replay and four checks of the proof export. The basic `./verify.sh` command omits the export stage. For the offline procedure used for the recorded checks, including the separate rebuild of the third-party libraries, follow [the detailed guide](VERIFICATION.md). Choose a fresh output directory for each rebuild. Plan for a multi-hour run. Inspect the scripts and verify the archive digest before running code.

If you have the exact manuscript files, check their fingerprints, the PDF destinations, TeX blocks and selected passages with

```sh
python3 -B scripts/clauses.py --pdf /path/to/cohomology.pdf --manuscript /path/to/cohomology.tex
```

Neither manuscript file is needed to compile or replay the proofs.

## Import the proofs

After a successful run with the default output directory, from this directory use

```sh
export LEAN_PATH="$(cat .verification/run/local-search-path.txt)"
lean -j1 -DwarningAsError=true audit/Statements.lean
```

A Lean file can then use `import Manuscript` to access the main statements and their proof dependencies, or `import Verification` for the complete import. They contain 3,155 and 6,753 project modules respectively. Use the same Lean toolchain and object locations as the build. The Lake default target `Expanded` covers only the earlier source layer. The verification script builds both source roots and checks their combined import.
