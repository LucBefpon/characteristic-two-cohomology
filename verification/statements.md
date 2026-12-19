# Statements in the earlier draft and corresponding Lean declarations

The rows below describe the base export. The section names and line numbers
refer to the earlier draft used by the formalization. They are retained as
historical identifiers. Use the [Lean client](../audit/Statements.lean) to
inspect the actual hypotheses and compare them with the [current paper](../paper/cohomology.pdf).
This table does not establish equivalence with the revised paper.

For each row the program starts at the theorem type. It visits project types,
definition bodies and inductive blocks. It skips the entire stored proof of
every theorem. Proof arguments and instance arguments in definitions are retained.
The declaration shown on each row must be reached in this way. Its specified
references are checked directly. The [witness table](export19-clause-paths.tsv)
includes individual references, edge labels, local exclusions and hashes of
the source lines. A local exclusion tests only for absence of a direct reference
at that declaration. These tests detect changes to the selected names. They
do not determine the order of binders, the numerical values of literals or
the mathematical meaning of a formula. Read the displayed Lean formulas for those.

| Clause | Source | Content | Theorem | Declaration checked |
| --- | --- | --- | --- | --- |
| A.01 | introduction 3–5 | Base field and connected reductive group | `Article.main_A` | `Article.main_A` |
| A.02 | introduction 3–5 | Smoothness and geometric hypotheses | `Article.main_A` | `CharTwo.AffineGroup.Reductive.mk` |
| A.03 | introduction 4–11 | Rational self-extensions of the first kernel | `Article.main_A` | `CharTwo.AffineGroup.FirstExt` |
| A.04 | introduction 7–11 | Endomorphisms modulo homotopy, with degree | `Article.main_A` | `Article.evaluation` |
| A.05 | introduction 20–24 | Reduced restricted nullcone and adjoint action | `Article.main_A` | `Article.evaluation` |
| A.06 | introduction 50–58 | Polynomial cycles, boundaries and cohomology classes | `Article.main_A` | `Article.evaluation` |
| A.07 | introduction 60–74 | Inversion, fixed ring and transfers | `Article.main_A` | `Article.evaluation` |
| A.08 | introduction 62–74 | Integer order using some fixed representative | `Article.main_A` | `Article.evaluation` |
| A.09 | introduction 75–86 | Reduced involution locus and conjugation | `Article.main_A` | `Article.evaluation` |
| A.10 | introduction 75–86 | Both descriptions of invariants | `Article.main_A` | `Article.evaluation` |
| A.11 | introduction 81–86 | Equivariant algebra isomorphisms | `Article.main_A` | `Article.evaluation` |
| A.12 | introduction 81–86 | Evaluation of polynomial cycles and of fixed elements | `Article.main_A` | `Article.evaluation` |
| A.13 | introduction 87–88 | Cohomological and polynomial degrees | `Article.main_A` | `Article.evaluation` |
| A.14 | introduction 88–89 | Separation, multiplicativity and stability | `Article.main_A` | `Article.evaluation` |
| A.15 | introduction 89–94 | Equivariant graded isomorphism | `Article.main_A` | `Article.evaluation` |
| A.16 | introduction 89–94 | Formula on each fixed representative | `Article.main_A` | `Article.evaluation` |
| A.17 | introduction 81–94 | Naturality and uniqueness of the three comparisons | `Article.natural` | `Article.natural` |
| A.18 | introduction 95–96 | Both rings in the ring-theoretic conclusions | `Article.main_A` | `Article.evaluation` |
| A.19 | introduction 95–96 | Finite generation, normal domain, finite self-injective dimension | `Article.main_A` | `Article.ringProperties` |
| A.20 | introduction 95–96 | Unique descent of the two actions by relative Frobenius | `Article.main_A` | `Article.factors` |
| F.01 | introduction 99–101 | A over the ground field without algebraic closedness | `Article.A_fields` | `Article.A_fields` |
| F.02 | orbits 238–242 | Criterion on one algebraic closure, conclusions over the original field | `Article.intrinsic` | `Article.intrinsic` |
| F.03 | orbits 244–261 | Geometric reducedness and compatibility with field extension | `CharTwo.scalarCompatibility` | `CharTwo.ScalarCompatibility.mk` |
| B.01 | introduction 143–147 | Every flag and every permitted choice of data | `Article.main_B` | `Article.main_B` |
| B.02 | introduction 143–147 | Prescribed maximal torus and positive Borel | `Article.at_pair` | `Article.at_pair` |
| B.03 | introduction 143–147 | Unique opposite, scheme intersection and original input tests | `Article.at_pair` | `Article.at_pair` |
| B.04 | introduction 143–147 | Existence at the group and flag levels | `Article.choices` | `Article.choices` |
| B.05 | introduction 143–157 | Integral characters, roots, reflections, longest element and cascade | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.mk` |
| B.06 | introduction 147–152 | Self-duality as the kernel of one plus the longest action | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.Γ` |
| B.07 | introduction 147–152 | Dominant self-dual monoid of the given group | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.Λ` |
| B.08 | introduction 147–152 | Integral rank of the self-dual lattice | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.r` |
| B.09 | introduction 152–160 | Componentwise cascade and simple-root conventions | `Article.at_pair` | `CharTwo.AffineGroup.Flag.Data.IndexConventions.mk` |
| B.10 | introduction 154–160 | Cohomological degree pairing | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.degree` |
| B.11 | introduction 154–160 | Sum of the cascade coroots | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.η` |
| B.12 | introduction 154–160 | Height pairing | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.height` |
| B.13 | introduction 154–160 | Sum of all positive coroots | `Article.main_B` | `CharTwo.AffineGroup.Flag.Data.twiceRho` |
| B.14 | introduction 161–164 | Both inverse scalar twists | `Article.main_B` | `Article.weights` |
| B.15 | introduction 166–170 | Induction of every character from the opposite Borel | `Article.choices` | `Article.choices` |
| B.16 | introduction 166–170 | Largest rational submodule with the stated height bound | `Article.main_B` | `Article.algebra` |
| B.17 | introduction 181–182 | Krull dimensions of the two original rings | `Article.main_B` | `Article.weights` |
| B.18 | introduction 182–188 | Weight-graded unipotent invariants | `Article.main_B` | `Article.algebra` |
| B.19 | introduction 181–189 | Equivariant height-graded algebra of sections | `Article.main_B` | `Article.algebra` |
| B.20 | introduction 188–190 | Good filtrations of both twists | `Article.main_B` | `Article.algebra` |
| B.21 | introduction 190–192 | Both gradings on the same isomorphism | `Article.main_B` | `Article.placement` |
| B.22 | introduction 191–196 | Exponent, local finiteness and finite-dimensional coefficients | `Article.main_B` | `Article.weights` |
| B.23 | introduction 191–196 | Equality of formal character series | `Article.main_B` | `Article.weights` |
| B.24 | introduction 197–199 | Canonical module for the original cohomological grading | `Article.main_B` | `Article.canonical` |
| B.25 | introduction 197–199 | Shift, multiplication and invariant generator | `Article.main_B` | `Article.canonical` |

## Statement dependencies

Each count includes project and client declarations reached from one statement
by the traversal above. The counts overlap. The full proof dependencies belong
to the [separate proof table](export19-claims.tsv).

| Theorem | Statement dependencies including the theorem | Definitions |
| --- | ---: | ---: |
| `Article.A_fields` | 933 | 321 |
| `Article.at_pair` | 1250 | 462 |
| `Article.choices` | 1206 | 437 |
| `Article.intrinsic` | 931 | 322 |
| `Article.main_A` | 933 | 321 |
| `Article.main_B` | 1144 | 418 |
| `Article.natural` | 725 | 250 |
| `CharTwo.scalarCompatibility` | 913 | 292 |
