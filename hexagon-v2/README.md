# Lean supplement to Hexagon 2612.04230v2

Lucas Wolff, *The cohomology ring of the first Frobenius kernel in characteristic two*

[Statement index](Index.md) · [Clause table](clauses.tsv) · [Combined theorem](verified/client/PhaseTwo/ManuscriptArticle.lean#L73) · [Reproduction guide](verified/VERIFICATION.md)

This supplement accompanies the [identified TeX and PDF](verified/provenance/manuscript.sha256) of the [59-page second edition](https://hexagonmath.org/2612.04230v2). The [earlier release](https://github.com/LucBefpon/characteristic-two-cohomology/tree/v1.0.1) remains available. The article’s discussion of formal verification describes that earlier development.

## What the statements cover

The [ground-field part](verified/client/PhaseTwo/ManuscriptArticle.lean) treats Theorem A, the factorization in Corollary 7.5 and the equivalence between conditions (4) and (6) of Theorem D over arbitrary fields of characteristic two. The geometric part treats B, C and D over algebraically closed fields of characteristic two. In particular, the shorthand “(4)–(6)” in the sealed notes refers only to the two endpoints over arbitrary fields. The six-way equivalence uses algebraic closedness. In Theorem C and the tangent-dimension and multiplicity corollary, local comparisons use corresponding k-points of the paired closures. The étale products apply at these marks away from the respective vertices, with the groups specified separately for varieties and invariant spectra. The closure order concerns closed subvarieties.

The [mathematical comparison](verified/review/README.md) explains the coordinate-ring and representation models. It distinguishes the encoded conclusions from comparisons with other standard constructions. In particular, the base package leaves open some identifications involving gluing on normal embeddings, covers in odd characteristic, Chow groups and pullbacks, existence of complex realizations and the Clifford construction of Spin. The [comparison guide](comparisons/GUIDE.md) explains which of these questions the additional models address and under what hypotheses. The index covers the lettered and numbered results and selected additional passages. Kernel checking applies to the Lean statements. It cannot by itself verify the translation of a printed assertion, every step of the prose proofs, the bibliography or priority.

**Correction to the index for B.** In row `B.upper`, the U-invariants of each untwist are isomorphic as a weight-graded algebra to k[Λ], where Λ is the monoid of **self-dual dominant weights** in the character lattice of the given torus. The paper defines Λ as the intersection of the dominant weights with the kernel of 1 + w₀. The [Lean definition](verified/verification/audit/Statements.log#L981) imposes both conditions. The original clause description in the recorded audit omitted self-duality. The two reading copies linked above correct the description. The proof and the statement in the paper are unchanged.

**Section 12.** The [formal straightening argument](verified/client/PhaseTwo/ManuscriptLateStraightening.lean) gives a direct way to check the direction of straightening. When comparing with Tange, pay attention to the direction of the content order.

## Additional comparison proofs

The [comparison supplement](comparisons/) adds 766 modules to the 6,753 below. Its separate [verification records](comparisons/evidence/validation.json) refer to the combined import. The original archive is unchanged.

Two [worked examples](examples/README.md) apply the comparison proofs to the dense open and to paired orbits in Section 8. They have their own kernel replay and are outside the four export checks.

The [geometric applications](applications/) add 107 modules and a combined import to the three example modules. They treat equivariance, compatible splittings, Picard groups and orthogonal representatives. The [verification records](applications/REPRODUCE.md) describe a separate fresh kernel replay and axiom audit. These additions are outside the comparison export checks.

## Base evidence and reproduction

The [audit](verified/verification/audit/summary.log) records a fresh kernel replay of 6,753 project modules. The [axiom inventory](verified/verification/audit/axioms.log) covers 96,768 distinct project names. Only `propext`, `Classical.choice` and `Quot.sound` occur. [Four export checks](verified/verification/export/summary.log) accepted the same proof stream. They share an export format, and two share Lean code. A second clean build in the same environment reproduced the object hashes and passed a second fresh replay. The [comparison record](comparison.json) includes the matching digest of the regenerated proof stream. The four external checks ran on the first stream.

The directory [verified](verified/) preserves the original unpacked verification archive byte for byte, including its prepublication wording, sealed index and build records. Its archive SHA-256 is `f696c4b0a150ea244c32e27a2bd3fadc146db67f57f4c31346742ee56a7a3b0b`. The two reading copies and comparison record are outside this archive. From the repository root, check the recorded evidence with Python 3.11 or later and a POSIX shell.

```sh
cd hexagon-v2/verified
./verify.sh --files-only
```

This command checks files and recorded evidence. For compilation, fresh replay and proof export, follow the [full guide](verified/VERIFICATION.md) in an isolated copy. See [provenance](verified/ORIGINS.md) for source layers and pinned dependencies. AI systems developed the formalization and assisted with the reviews. The automated checks do not constitute human refereeing.

## Reading the sealed guides

The article checks use the second edition. The repository's original PDF and the theorem numbering in its older Lean sources belong to earlier drafts. The label “Any” in the first row of the index concerns the combined theorem and its separate field hypotheses. Both Frobenius postcompositions in D are in the algebraically closed part. For C the local comparisons concern corresponding **closed points** over that field. The possible broader reading of the printed word “points” is outside the claim here.

The full audit imports `Verification`. The two stages of the first clean project build comprise 4,706 and 2,047 modules. The subsequent reproduction used a separate output directory on the same host. Its comparison summary is included above. The original compiler helpers outside the logical dependency graph are discussed in the [audit guide](verified/VERIFICATION.md). A successful fresh build can have different binary hashes.

Some links in the archived commentary land near the intended definition. These shortcuts lead to the relevant declarations.

| Archived guide | Declaration |
| --- | --- |
| [Sections10-12.md L137](verified/review/Sections10-12.md#L137) | [`independence by doubling columns`](verified/client/PhaseTwo/ManuscriptLatePfDouble.lean#L49) |
| [Springer.md L22](verified/review/Springer.md#L22) | [`Root support and exclusion of double roots`](verified/client/PhaseTwo/ManuscriptBoundGeometry.lean#L52) |
| [Sections10-12.md L105](verified/review/Sections10-12.md#L105) | [`exampleChangeType`](verified/src/CharTwo/ExampleG2SL4.lean#L168) |
| [AB.md L60](verified/review/AB.md#L60) | [`CharTwo.Direct.theoremB`](verified/src/CharTwo/DirectB.lean#L75) |
| [D.md L44](verified/review/D.md#L44) | [`TypeAC`](verified/src/PhaseTwo/ACDiagram.lean#L46) |
| [D.md L59](verified/review/D.md#L59) | [`Absolute`](verified/src/PhaseTwo/DerivedCoverForms.lean#L42) |
| [AB.md L23](verified/review/AB.md#L23) | [`Reductive`](verified/src/CharTwo/Reductive.lean#L56) |
| [AB.md L56](verified/review/AB.md#L56) | [`TightRegular`](verified/src/PhaseTwo/ClausesRegular.lean#L30) |
| [Degrees.md L177](verified/review/Degrees.md#L177) | [`fundDegree`](verified/src/CharTwo/DegreeTableBase.lean#L582) |
| [TableSp.md L55](verified/review/TableSp.md#L55) | [`Row.orbits`](verified/client/PhaseTwo/ManuscriptTableSpRow.lean#L38) |
| [Polynomial.md L3](verified/review/Polynomial.md#L3) | [`PolynomialRing`](verified/client/PhaseTwo/ManuscriptPolynomialVertexBase.lean#L10) |

The terms of the earlier distribution are unchanged. This supplement grants no additional license. Lean and Mathlib retain their respective licenses.
