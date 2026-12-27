# Provenance and scope

The reference is the Hexagon edition 2612.04230v2 of Lucas Wolff's *The cohomology ring of the first Frobenius kernel in characteristic two*. The [two manuscript digests](provenance/manuscript.sha256) identify the PDF and TeX used in the comparison. Neither file is redistributed here.

The article's historical verification account at TeX lines 4171–4208 describes the public `v1.0.1` development. Its `Article.main_A` and `Article.main_B` have their original meanings and hypotheses. Later results discharge hypotheses of earlier arguments or take different proof routes. For the printed statements, use [PhaseTwo.Manuscript.main](client/PhaseTwo/ManuscriptArticle.lean#L73) and [the correspondence review](review/README.md).

## Source layers

The name in the first column is the label in [layers.tsv](provenance/layers.tsv). Every file in that table is carried byte for byte.

| Layer | Modules | Content |
| --- | ---: | --- |
| `v1.0.1` | 2,013 | Public proof sources from `LucBefpon/characteristic-two-cohomology`, commit `fe7417b63474fbeb801fcc67e7f492a2a83713c7`. The [original proof inventory](provenance/public-v1.0.1.sha256) has paths relative to `src`. |
| `v1.0.1-root` | 1 | [Cohomology](src/Cohomology.lean), the public importer |
| `Rev59` | 49 | `AstraSprint` and `Rev59`, including [the earlier release predicates](src/Rev59/ReleaseBase.lean) |
| `LeviCheck` | 23 | [Levi restriction](src/LeviCheck/Restriction.lean), [consequences](src/LeviCheck/Consequences.lean) and supporting lemmas |
| `PhaseTwo` | 2,619 | Work through the research checkpoint, including the [splitting proof](src/PhaseTwo/Splitting.lean) and geometric results |

[Expanded](src/Expanded.lean) brings the first build to 4,706 modules. [PROJECT.sha256](PROJECT.sha256) covers them, the pins, the original inventories and the direct dependency list. The 2,619-file checkpoint manifest has SHA-256 `afaa9c16f36eb0bfc2efd6e6aac2c2265fe1dd83e9edb44dc35d471d9b0850bf`. The [source checks](scripts/signatures.py) reconstruct it in its original path convention from the layer table.

[CLIENT.sha256](CLIENT.sha256) covers 2,045 further proofs and statement modules in `client/PhaseTwo` plus the two importers [Manuscript](client/Manuscript.lean) and [Verification](client/Verification.lean). These sources use the same namespace without replacing any first-stage module. The complete import thus has 6,753 project modules. Its dependency list includes the smaller 3,155-module import for the main theorem. Earlier check-only modules, private declarations, automatically generated helpers and research results are retained in the full check. Module counts include files that only import or inspect other declarations.

## Research checkpoint

The earlier sources include material beyond the article. Examples include [a common splitting field](src/PhaseTwo/DAbsolute.lean), [based actions on marked sets](src/PhaseTwo/OrbitFieldStarIterated.lean), [local comparison for specified marks](src/PhaseTwo/OrbitFieldGradedLocalFormalMarks.lean), [integration for perfect reduced algebras](src/PhaseTwo/PerfectIntegrationFamily.lean) and [a representing cover](src/PhaseTwo/DIntegrationCover.lean). These have their own field, marking and scalar-extension hypotheses. They do not assert that every geometric mark is rational or that every conclusion in D holds over arbitrary fields. The release review tracks the manuscript separately.

## Pinned environment and checks

* [lean-toolchain](lean-toolchain) fixes Lean 4.36.0. The compiler commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
* [lake-manifest.json](lake-manifest.json) pins nine dependency checkouts, including mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [direct imports](audit/direct-imports.txt) are the 207 mathlib modules named in the first stage. The [external source hashes](provenance/external-sources.sha256), [ordered build list](provenance/library-order.txt) and [external binary hashes](provenance/external-binaries.sha256) describe the available 3,886-module dependency cache. The [import report](verification/audit/imports.json) distinguishes the part loaded by the project and the modules supplied by the toolchain.
* [CHECKS.sha256](CHECKS.sha256) fixes the audit programs, driver scripts, source seals, statement tables and provenance files. [SHA256SUMS](SHA256SUMS) covers all distributed files except itself. It also covers the documentation and the recorded [evidence](verification/FILES.sha256).
* No compiled Lean modules, package checkouts, local search paths or multi-gigabyte proof stream are bundled. The [verification guide](VERIFICATION.md) explains how to regenerate them.

These digests detect changes relative to the recorded inputs. Authenticating a distribution requires a trusted copy of its digest. This is an unpublished verification candidate. No new licensing terms are asserted by this package.
