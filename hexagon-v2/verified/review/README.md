# Correspondence with the article

The review uses Lucas Wolff, *The cohomology ring of the first Frobenius kernel in characteristic two*, Hexagon edition 2612.04230v2. The [TeX and PDF hashes](../provenance/manuscript.sha256) fix the text. Line references use that TeX source. The [printed destinations](../provenance/printed.tsv) identify the first page and vertical position of each statement in the 59-page PDF. Older comments in the proof files can have different numbering.

**Finding.** Each clause of Theorems A–D and Corollary 7.5 has a Lean counterpart under the conventions below. The comparison found no contradictory assertion or pending mathematical input in those conclusions. The results in this package go beyond the historical verification described near the end of the article. The [reader's index](Index.md) links directly to the declarations as Lean printed them, including implicit arguments. The [verification guide](../VERIFICATION.md) explains the separate evidence about proof correctness.

## How to read the main theorem

Start at [PhaseTwo.Manuscript.main](../client/PhaseTwo/ManuscriptArticle.lean#L73). Inspect [Statements](../client/PhaseTwo/ManuscriptArticle.lean#L64) before [GeometricStatements](../client/PhaseTwo/ManuscriptArticle.lean#L54). The former takes an arbitrary field of characteristic two. Only the geometric part introduces algebraic closedness. The formalization uses ordinary small types (`Type`) for fields, coordinate rings and test rings. An additional universe parameter occurs in the module tests for tight closure. An affine group is given by its coordinate Hopf algebra, and a group morphism acts contravariantly on functions. Reductivity includes smoothness, geometric connectedness and the geometric radical condition.

| Text | Statement to inspect | Main checks |
| --- | --- | --- |
| A, 233–260, and 7.5, 1913–1917 | [Evaluation](../client/PhaseTwo/ManuscriptAB.lean#L28), [LeviTests](../client/PhaseTwo/ManuscriptWitnesses.lean#L24) | [Both evaluation maps, the order filtration, symbols, splitting, compatibility, surjectivity, ring properties and factorization](AB.md) over every characteristic-two field |
| B, 310–328 | [Weights](../client/PhaseTwo/ManuscriptAB.lean#L72) | [Both untwists, height and cohomological gradings, Levi kernels, character and canonical generator](AB.md) over the algebraically closed field |
| C, 360–388 | [Closures](../client/PhaseTwo/ManuscriptC.lean#L94), [Descent](../client/PhaseTwo/ManuscriptC.lean#L57), [LocalComparison](../client/PhaseTwo/ManuscriptWitnesses.lean#L36) | [Order, stabilizers, differentials, descent, marked tangent cones, multiplicities, local products, invariants, face and pullback](C.md) |
| D, 409–429 | [Integration](../client/PhaseTwo/ManuscriptD.lean#L70), [Tests](../client/PhaseTwo/ManuscriptD.lean#L50) | [Uniqueness among functions on points, integration along lines, bijectivity, pullback and the six tests](D.md) |
| After D, 431–448 | [PairedTests](../client/PhaseTwo/ManuscriptArticle.lean#L35), [Refinements](../client/PhaseTwo/ManuscriptRefinements.lean#L25), [theoremD_field](../client/PhaseTwo/ManuscriptD.lean#L28) | [Moving Levi, paired orbits, products, contractions, relative Frobenius and the precise field extension of the assertion](D.md) |

Three distinctions matter when checking the quantifiers.

1. **Levi subgroups.** The scheme complement test supplies reductivity of the source and is equivalent to the torus-centralizer test over an algebraic closure. A condition just on the image of geometric points would miss nilpotent thickenings. The remaining point-image formulation explicitly includes reductivity. The restriction result supplies the good filtration needed for the actual kernels.
2. **Flags and roots.** The combined theorem supplies existence and handles all choices in its stated tests. The group and its Levi can have separate flags. In C the chosen marked pair is a pair of corresponding closed points, and chart witnesses can depend on the closure and mark.
3. **Point maps and rational actions.** The integration function of D is initially just a map on field-valued points. Each line is required to come from a group morphism with the given derivative. The regularity of the whole bijection is one of the equivalent tests. Rational equivariance on coordinate rings has its scheme meaning, even over finite fields. Over arbitrary characteristic-two fields the equivalence in D is specifically (4) with (6) for the full varieties.

The [73 clause rows](clauses.tsv) were checked against the statements and the underlying definitions. For each theorem group a second review independently examined the hypotheses and conclusions. [Types.lean](../audit/Types.lean) also follows dependencies of types, ordinary definitions and inductive constructors, without entering theorem proofs. The [resulting paths](../verification/audit/type-paths.tsv) give a check on where each predicate enters the local statement and the combined theorem. Occurrence alone cannot establish that a predicate has the right mathematical meaning.

## Supporting results

The [numbered inventory](numbered.tsv) includes every lettered theorem and all 60 numbered lemmas, propositions, theorems, corollaries and examples. The statement anchors point to entry points for the proofs. The detailed reviews identify assertions that require more than one declaration.

* [Sections 1–7](Sections1-7.md) cover the other 22 statements in these sections. See also [polynomiality and the product decomposition](Polynomial.md).
* [Sections 8–9](Sections8-9.md) cover 17 statements. Detailed guides treat [embeddings](Atlas.md), [the four Cartesian restrictions](Interval.md), [chambers and type C₃](TableC.md), [Sp₄](TableSp.md) and [G₂](TableG.md).
* [Sections 10–12](Sections10-12.md) cover 20 statements. Further guides treat [the Picard formula](Springer.md), [prescribed labels](PicardLabel.md), [regular elements](Picard.md), [character fibres](Steinberg.md), [degree formulas and tables](Degrees.md), [the general linear group](LinearGroup.md) and [the defining ideal](LinearIdeal.md).

The [18 further passages](additional.tsv) include selected examples, tables and consequences outside the numbered environments. The selections can overlap. The proof of a statement may follow a different argument. The inventories make no claim about every sentence of exposition, every intermediate claim in printed proofs, historical priority or the accuracy of all citations.

## Boundaries of verification

The mathematical dictionary remains a reader's responsibility. In particular, this package does not formalize the following independent comparisons.

* **A–D.** Moving between the coordinate, functor-of-points and usual scheme descriptions uses the standard affine dictionary. Self-Ext is computed using resolutions and compared to extension sequences. Induction uses equivariant regular functions. The canonical module uses graded local duality. There is no separate comparison to a general library of derived categories or flag-scheme sheaf cohomology. The arbitrary-field strong F-regularity assertions use the splitting and tight-closure formulations described in [the A review](AB.md). F-finiteness enters only the separately stated finite-module version.
* **8.1 and 8.6.** The [atlas proof](Atlas.md) uses rational affine charts, regularity near the identity, an open-orbit overlap and closed-point stability. Passage from an abstract equivariant scheme to such charts and interpretation of compatible restrictions as a glued sheaf map use the geometric dictionary.
* **10.3.** Line bundles on an affine scheme use tensor-invertible modules. The positive-characteristic unipotent formula takes the [specified cover of the derived group](../client/PhaseTwo/ManuscriptSpringerPresentation.lean#L42), with simple coroots an integral basis over an algebraic closure. In characteristic two the formalization also constructs a cover. In odd characteristic it neither constructs the cover from the target alone nor proves equivalence with every categorical definition of simple connectivity.
* **10.4.** The proof uses integral prime cycles, affine-line families and pullback along general translates with the generic lengths. The [section review](Sections10-12.md) explains the comparison and uniqueness established within these presentations. An independent identification with a principal-divisor or refined Gysin formalism remains outside the result.
* **11.1 and degree tables.** The form is proved for any characteristic-zero realization of the indicated group and irreducible representation with matched based data. There is no existence or classification theorem for such complex realizations. The [degree tables](Degrees.md) are indexed by their indicated based types.
* **12.4.** The proof uses the split isometry and vector representations, with the low-rank identifications specified in the [section review](Sections10-12.md). It proves the stated rank and preimage results in those models. A comparison with an independent Clifford-algebra construction of Spin and an ambient fppf surjectivity theorem onto a separately constructed SO have not been supplied.

The [source history](../ORIGINS.md) distinguishes the research checkpoint from the manuscript-specific proofs. Additional generalizations carried with the checkpoint do not enlarge the claimed field scopes of the printed statements.
