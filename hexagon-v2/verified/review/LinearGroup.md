# General linear cohomology in §12

**The presentation and minimality assertions in TeX lines 4018–4033 are proved.**
Line 3394 restores the standing assumption that the characteristic-two field
\(K\) is algebraically closed. The self-Ext statements use this assumption.
The polynomial ideal and scalar selection results work over any characteristic-two
field. Import `PhaseTwo.ManuscriptLinearMinimalTwo` to include all the results below.

| Printed claim | Lean endpoint |
|---|---|
| 4018–4022, the reduced square-zero ideal and doubled grading | [`LinearCone.linear_presentation`](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L59) |
| 4019, the literal determinant equation | [`Minimal.equations_iff`](../client/PhaseTwo/ManuscriptLinearMinimalDeterminant.lean#L49) |
| 4022–4026, sizes one and two | [`size_one`](../client/PhaseTwo/ManuscriptLinearMinimalSmall.lean#L17), [`size_two`](../client/PhaseTwo/ManuscriptLinearMinimalTwo.lean#L18), [`quadratic_irreducible`](../client/PhaseTwo/ManuscriptLinearMinimalTwo.lean#L51) |
| 4028–4031, exactly which scalar equations are needed | [`LinearCone.scalar_rule`](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L25), [`Minimal.scalar_iff`](../client/PhaseTwo/ManuscriptLinearMinimal.lean#L20) |
| 4031–4033, trace elimination and minimality for \(n\ge 3\) | [`Minimal.minimal_presentation`](../client/PhaseTwo/ManuscriptLinearMinimal.lean#L43) |

Here `LinearCone` means `PhaseTwo.ManuscriptLate.LinearCone` and `Minimal`
is its subnamespace.

## Identifying the group, the cone and cohomology

In `PhaseTwo.ManuscriptLinearGroup` the [coordinate ring](../client/PhaseTwo/ManuscriptLinearGroupCoordinates.lean#L32)
is the localization of the polynomial ring in the \(n^2\) entries at the
determinant. The [group and natural point equivalence](../client/PhaseTwo/ManuscriptLinearGroupCoordinates.lean#L93)
identify its points with invertible matrices over every commutative
\(K\)-algebra. The proofs of [smoothness](../client/PhaseTwo/ManuscriptLinearGroupSmooth.lean#L32)
and [reductivity](../client/PhaseTwo/ManuscriptLinearGroupReductive.lean#L56)
supply the hypotheses used in cohomology. The [natural representation](../client/PhaseTwo/ManuscriptLinearGroupNatural.lean#L34)
is faithful on test algebras, and [`lieEquiv` and `lie_square`](../client/PhaseTwo/ManuscriptLinearGroupNatural.lean#L66)
identify the restricted square with \(Y\mapsto Y^2\).

The [centered matrix entries](../client/PhaseTwo/ManuscriptLinearGroupCentral.lean#L44)
give conjugation-stable parameters. They prove [smoothness of centralizers](../client/PhaseTwo/ManuscriptLinearGroupCentral.lean#L63)
for [all closed subgroup schemes](../client/PhaseTwo/ManuscriptCentralCyclic.lean#L86).
[Corollary 10.5](../client/PhaseTwo/ManuscriptSquaresAll.lean#L34) therefore [applies to this group](../client/PhaseTwo/ManuscriptLinearGroupCentral.lean#L68)
and gives the [image of evaluation as the squares](../client/PhaseTwo/ManuscriptSquares.lean#L40).
The target uses [`FirstExt` and its resolution grading](../src/CharTwo/BarGroup.lean#L21)
for the first Frobenius kernel. [`Untwist`](../src/CharTwo/Untwist.lean#L40)
acts by \(c^2\) in the original algebra for a scalar \(c\).

[`square`](../client/PhaseTwo/ManuscriptLinearGroupExt.lean#L25)
maps an ordinary cone function \(f\) to the class whose
[derived evaluation](../src/CharTwo/DerivedEvaluation.lean#L26) is \(f^2\).
The map is bijective and [equivariant](../client/PhaseTwo/ManuscriptLinearGroupExt.lean#L62).
[`square_degree` and `odd_zero`](../client/PhaseTwo/ManuscriptLinearGroupDegrees.lean#L46)
prove that ordinary degree \(d\) gives precisely degree \(2d\) and every
odd piece vanishes. The actual map from matrix polynomials is
[surjective onto the cone ring](../client/PhaseTwo/ManuscriptLinearGroupCone.lean#L31).
Its [kernel](../client/PhaseTwo/ManuscriptLinearGroupCone.lean#L52)
is the [intersection of evaluation kernels over all square-zero matrices](../client/PhaseTwo/ManuscriptLinearGroupCone.lean#L23).

## Which equations survive

[`allEquations`](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L17) uses all
[entries of \(X^2\) and characteristic coefficients](../src/ExtensionA204/ConcreteExamples.lean#L1699)
\(C_s=[t^{n-s}]\det(tI+X)\), \(1\le s\le n\).
[`determinant_coeff`](../client/PhaseTwo/ManuscriptLinearMinimalDeterminant.lean#L26)
verifies this sign and indexing convention. The [selected ideal](../client/PhaseTwo/ManuscriptLinearScalar.lean#L46)
keeps precisely [\(s=2^r\) with \(2s\le n+1\)](../client/PhaseTwo/ManuscriptLatePfScalars.lean#L15).
The proof uses the [alternating block](../client/PhaseTwo/ManuscriptLinearBlock.lean#L40)
with upper right block \(X\), lower left \(X^\top\), and
[the comparison of scalar coefficients](../client/PhaseTwo/ManuscriptLinearScalar.lean#L27).
The two ideals agree before taking radicals. [Primality](../client/PhaseTwo/ManuscriptLinearDomain.lean#L80)
and [`defining_ideal`](../client/PhaseTwo/ManuscriptLinearPresentation.lean#L44)
close the vanishing-ideal hypothesis of [the group comparison](../client/PhaseTwo/ManuscriptLinearGroup.lean#L59).
See the [linear algebra proof](LinearIdeal.md) for the argument supplying the
result cited from Weyman.

For \(n=1\) the ideal is \((X_{11})\). For \(n=2\) the [trace substitution](../client/PhaseTwo/ManuscriptLinearMinimalSmall.lean#L55)
gives \(\left(\begin{smallmatrix}a&b\\c&a\end{smallmatrix}\right)\).
[Direct multiplication](../client/PhaseTwo/ManuscriptLinearMinimalSmall.lean#L35)
gives \(X^2=(a^2+bc)I=(\det X)I\). The kernel is exactly \((a^2+bc)\).
Lean derives irreducibility from the general primality result and the nonzero
polynomial, bypassing the printed primitivity argument.

The [diagonal test](../src/ExtensionA204/ConcreteExamples.lean#L1721) separates a
necessary \(C_s\) from the matrix equations and all lower coefficients.
[Homogeneous projection](../client/PhaseTwo/ManuscriptLinearMinimalProjection.lean#L84)
extends this test to **all** other coefficients. For \(n\ge 3\) the
[degree-two projection](../client/PhaseTwo/ManuscriptLinearMinimalQuadratic.lean#L56)
also rules out dependence using \(C_2\). The [sparse tests](../client/PhaseTwo/ManuscriptLinearMinimalSparse.lean#L47)
use \(E_{ik}+E_{kj}\) for three distinct indices, or \(E_{ib}+E_{bi}\)
to isolate a diagonal entry together with the omitted one.

The [trace identity](../client/PhaseTwo/ManuscriptLinearMinimalTrace.lean#L16)
permits any omitted diagonal entry \(b\) of \(X^2\), independently of
the [diagonal variable \(a\) eliminated by \(C_1\)](../client/PhaseTwo/ManuscriptLinearMinimalEliminate.lean#L33).
[`rest b`](../client/PhaseTwo/ManuscriptLinearMinimalRelations.lean#L18) selects the
remaining equations. [`toExt` and its kernel](../client/PhaseTwo/ManuscriptLinearMinimalExt.lean#L27)
give a surjective map to inverse-twisted self-Ext with exactly these substituted relations.
[Each relation](../client/PhaseTwo/ManuscriptLinearMinimalRelations.lean#L92)
lies outside the ideal generated by the others. [Dual-number tests](../client/PhaseTwo/ManuscriptLinearMinimalGenerators.lean#L58)
show that [each surviving degree-two generator](../client/PhaseTwo/ManuscriptLinearMinimalExt.lean#L60)
lies outside the \(K\)-subalgebra generated by the others.
