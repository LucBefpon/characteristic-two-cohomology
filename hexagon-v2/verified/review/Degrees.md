# Character reciprocity, Poincaré numerators and the degree tables

This review covers the unnumbered assertions at TeX lines 3430–3533. The
group results here use a finite type affine group over an algebraically
closed field of characteristic two, reductive in the project's sense,
with a flag and the associated root data. The root-system computations
alone are integral. New theorem names below are relative to
`PhaseTwo.ManuscriptDegrees`.

## Lines 3430–3437. The rational identity

[`Rational.poincare`](../client/PhaseTwo/ManuscriptDegreesField.lean#L79)
proves
\(P_G(t^{-1})=t^D P_G(t)\) in the fraction field of \(\mathbb Z[P][t]\).
Its polynomials \(p,s\) satisfy \(s(0)=1\) and
\(sP_G=p\) as formal series for **each** of the Ext, cup and induced-section
expressions. Both denominators are proved nonzero.
[`inverseVariable`](../client/PhaseTwo/ManuscriptDegreesField.lean#L30)
fixes the group-ring coefficients and substitutes \(t^{-1}\).
[`character_reciprocity`](../client/PhaseTwo/ManuscriptDegreesCharacterReciprocity.lean#L70)
is the polynomial identity with degree bounds before division.

* [`extChar`, `cupChar`, `nablaChar`](../src/CharTwo/CharacterSeries.lean#L40)
  are integral weight multiplicities. The two cohomology representations
  are Frobenius untwisted, as in the equation at lines 322–325.
  [`nat_part`](../client/PhaseTwo/ManuscriptDegreesProjection.lean#L57)
  identifies the simultaneous grading and weight subspace.
  [`rational`](../client/PhaseTwo/ManuscriptDegreesRational.lean#L50)
  uses Noetherian induction and the
  [colon-ideal recurrence](../client/PhaseTwo/ManuscriptDegreesCharacters.lean#L109).
* [`Opposition.self_dual`](../client/PhaseTwo/ManuscriptDegreesDuality.lean#L65)
  proves equality of multiplicities at \(a\) and \(-a\) in **every
  cohomological degree**. It uses a
  [restricted Lie algebra equivalence](../client/PhaseTwo/ManuscriptDegreesRestricted.lean#L88)
  intertwining the torus with its inverse. The Ext character and the sum
  of induced characters at that degree agree with this character by
  [`cupChar_eq` and `extChar_eq`](../src/CharTwo/CharacterSeries.lean#L63).
* [`even_D_reductive`](../src/Extension2C/PoincareOrbits.lean#L1189)
  proves evenness. The new proof uses
  [powers of parameters](../client/PhaseTwo/ManuscriptDegreesParameters.lean#L79)
  and the shift \(D\). In the grading by the lattice modulo \(2^k\)
  these powers have weight zero. The
  [sum of the weights with multiplicities](../client/PhaseTwo/ManuscriptDegreesBasis.lean#L86)
  vanishes, giving [symmetry of the quotient](../client/PhaseTwo/ManuscriptDegreesSocle.lean#L99).
  [`finite_reciprocity`](../client/PhaseTwo/ManuscriptDegreesFinite.lean#L96)
  retains inversion of weights. [`combined`](../client/PhaseTwo/ManuscriptDegreesReciprocity.lean#L77)
  uses separation of finite supports by these reductions.

This establishes the printed identity with actual characters. It does
not formalize the cited general theorem on dualizing equivariant
resolutions, the general Weyl character formula, or a separate
self-duality theorem for every individual induced summand of every
self-dual highest weight. The proof uses self-duality of the coefficients
of \(P_G\).

## Lines 3439–3462. Every orbit closure

[`Generic.orbit_numerator`](../client/PhaseTwo/ManuscriptDegreesOrbit.lean#L111)
starts with **any** restricted-square-zero vector. It finds a translate
satisfying [`GeneralCovered`](../client/PhaseTwo/ManuscriptDegreesOrbit.lean#L34)
and proves equality of the orbit-closure ideals and of the defects with
the original representative. The coordinate algebra is the
[quotient of the nullcone ring](../src/AstraSprint/OrbitClosure.lean#L32)
by the [vanishing ideal of the adjoint orbit](../src/ExtensionA204/FaceAndDoubleRees.lean#L1097).
The action `Y` is the descended action and `Y.firstInvariants` is \(A_Z\)
by [`first_eq_lie`](../src/CharTwo/FixedAlgebras.lean#L116). The
[orbit row](../src/CharTwo/VertexOrbitGeometry.lean#L61) gives Krull
dimension \(m=D(J)\). The surviving highest weights are exactly the
face, and the restriction map is surjective. The original
[`exists_covered`](../src/PhaseTwo/RepDetected.lean#L79) already gave
the numerator for a choice of parameters.

* **3440–3447.** [`Numerator`](../src/AstraSprint/OrbitPoincare.lean#L40)
  identifies the graded Hilbert series with the
  [locally finite face sum](../src/Extension2C/PoincareOrbits.lean#L145).
  Multiplication by \((1-t^2)^m\) yields the image of a polynomial over
  \(\mathbb N\). Its degree is \(2m-a\), where \(a=d(\delta_J)\), with
  \(a\le 2m\), constant and leading coefficient one, equality to its
  reverse, and coefficient symmetry.
* **3447–3451.** [`Generic.General`](../client/PhaseTwo/ManuscriptDegreesFamily.lean#L27)
  exhibits a polynomial in coordinates on tuples of \(m\) degree-one
  forms, taking value one at some tuple. At **every** tuple where it is
  nonzero the evaluation map from the polynomial algebra is injective
  and finite. [`open_family`](../client/PhaseTwo/ManuscriptDegreesGeneral.lean#L22)
  proves this via a determinant on a high-degree piece.
  [`square_system`](../client/PhaseTwo/ManuscriptDegreesSquares.lean#L23)
  and [`general_of_row`](../client/PhaseTwo/ManuscriptDegreesFamily.lean#L47)
  give the literal squares in \(A_Z\), a degree-two system and a
  regular sequence. Cardinality zero allows the empty system.
  [`canonical_original`](../client/PhaseTwo/ManuscriptDegreesCanonical.lean#L28)
  gives a generator in degree \(a\) for the original \(K\)-algebra.
  [`Omega` and `Generates`](../src/CharTwo/CanonicalLocal.lean#L100)
  use the dual of local cohomology in degree \(-a\) and bijective
  multiplication at all integer shifts. This is the convention
  \(\omega_{A_Z}\cong A_Z(-a)\). The older `Numerator` also includes
  the shift on the scalar untwist.
* **3452–3454.** [`artinian_gorenstein`](../client/PhaseTwo/ManuscriptDegreesArtinian.lean#L48)
  proves the quotient Artinian and Gorenstein by self-injectivity.
  [`socle_degree`](../client/PhaseTwo/ManuscriptDegreesSocleDegree.lean#L23)
  identifies annihilation by every positive homogeneous element with
  membership in the indicated quotient piece. `General` gives its
  dimension one. [`perfect_pairing_of_pairingAt`](../src/Extension2C/PoincareAlgebra.lean#L1196)
  gives a single functional supported in that degree, detecting every
  nonzero homogeneous class by multiplication against the complementary
  degree. The numerator coefficients are quotient dimensions.
* **3456–3462.** [`defect`](../src/AstraSprint/OrbitPoincare.lean#L34)
  is dimension minus rank of the orbit differential. The equality
  \(h_Z(1)=2^{f_y}\deg Z\) in `Numerator` uses
  [`lower_degree_defect`](../src/AstraSprint/OrbitPoincare.lean#L85).
  [`lift_basis`](../client/PhaseTwo/ManuscriptDegreesLifts.lean#L22)
  lifts any homogeneous quotient basis to a graded free basis with
  cardinality \(h_Z(1)\). [`moduleBasis`](../src/Extension2C/PoincareAlgebra.lean#L1018)
  is the corresponding polynomial-module basis. The rank of \(k[Z]^2\)
  is the fraction-field rank, computed via
  [linear normalization](../src/Extension2C/PoincareAlgebra.lean#L1875),
  [Frobenius](../src/Extension2C/PoincareAlgebra.lean#L2478) and
  [the tower computation](../src/Extension2C/PoincareAlgebra.lean#L2543).
  [`HasConeDegree`](../src/Extension2C/PoincareAlgebra.lean#L1678)
  uses the ambient standard grading, degree one for a point and otherwise
  the limit of \(\dim k[Z]_n/\binom{n+m-1}{m-1}\). No identification
  with an independently defined intersection number is claimed.

## Lines 3464–3479. The full cone and the examples

[`poincare_full_nullcone`](../src/Extension2C/PoincareOrbits.lean#L1386)
uses `G.H` in its cohomological grading. The socle degree is \(D\).
Local cohomology can be nonzero only for \(p=D,\ q\le -D\) and is nonzero
at \((D,-D)\), giving the stated maximum zero. Lines 3467–3468 are
literature comparisons with finite groups.

| Group | Checked claims and evidence |
|---|---|
| \(\mathrm{SL}_3\) | [`poincare_SL3`](../src/Extension2C/PoincareOrbits.lean#L1623) gives \(D=4\), \(\dim H^2=8\), odd vanishing and \(1+4t^2+t^4\) on the concrete group. |
| \(\mathrm{SL}_4\) | [Odd vanishing and the low-degree decomposition](../src/Extension2C/PoincareOrbits.lean#L1811), [`dimensions`](../src/AstraSprint/SL4Cohomology.lean#L108) and [`explicit_SL4`](../src/AstraSprint/SL4Numerator.lean#L41) give \(21,168\) and \(1+13t^2+28t^4+13t^6+t^8\) over \((1-t^2)^8\). Neither dimension is assumed. |
| \(G_2\) | [`explicit_G2`](../src/AstraSprint/SL4G2Frame.lean#L332) proves the Hilbert-series comparison, including the required Lie identification. [`g2_numbers`](../client/PhaseTwo/ManuscriptDegreesExamples.lean#L35) gives both dimensions, evenness and the same numerator for a semisimple group of based type \(G_2\). [`g2_weights`](../client/PhaseTwo/ManuscriptLateClassicalG2Source.lean#L21) supplies the fundamental weights. |

[`barExt_degree`](../src/CharTwo/BarGroup.lean#L30) relates the cup and
derived Ext gradings. The numerical examples do not require the general
Weyl dimension formula.

## Lines 3481–3503. Descent and the classical families

[`HasType`](../src/CharTwo/DegreeTableBridge.lean#L32) is a bijection
of the indexed nodes with the actual simple roots preserving Cartan
pairings. [`cascade_eq`, `η_eq` and `degree_eq`](../src/CharTwo/DegreeTableBridge.lean#L321)
identify the group's cascade and coroot sum and compute the degree of
any character in simple-coroot coordinates. The
[opposition action](../src/CharTwo/DegreeTableBridge.lean#L368) acts
on these coordinates by the table permutation.

For arbitrary central form, [`TrivialCentral`](../client/PhaseTwo/ManuscriptDegreesDescent.lean#L22)
tests all cocharacters of \(T\) commuting pointwise with \(G(K)\).
[`coordinate_ext` and `criterion`](../client/PhaseTwo/ManuscriptDegreesDescent.lean#L49)
give uniqueness and identify \(\Lambda\).
[`descent`](../client/PhaseTwo/ManuscriptDegreesDescent.lean#L97)
characterizes nonzero Ext and cup degrees exactly by nonnegative
opposition-invariant tuples lifting to such a character of \(T\).
[`orbit_sum`](../client/PhaseTwo/ManuscriptDegreesOdd.lean#L24) counts
a fixed node once and a pair by its sum. This implements the
central-torus prescription in lattices. It does not require choosing
an actual fundamental character of \(G\) at a node where it fails to descend.

Node numbers below are one-based. In Lean node \(i\) has index \(i-1\).
[`lineA`, `pairD`, `pairB` and `shortB`](../client/PhaseTwo/ManuscriptDegreesCoordinates.lean#L14)
check the indicated coordinate contributions, including \(2e_n\) for
the last short root in odd \(B_n\).

| Family | Cascade, degrees and opposition |
|---|---|
| \(A_{m-1}\) | [`cascadeA`](../src/CharTwo/DegreeTableA.lean#L225) and [`typeA_fundDegree`](../src/CharTwo/DegreeTableA.lean#L496) give \(\min(i,m-i)\). [Opposition](../src/CharTwo/DegreeTableA.lean#L585) reverses the nodes. |
| \(C_n\) | [The roots \(2e_i\)](../src/CharTwo/DegreeTableC.lean#L298), [their coroots](../src/CharTwo/DegreeTableC.lean#L406) and [`cascadeC`](../src/CharTwo/DegreeTableC.lean#L449) give [degree \(i\) and trivial opposition](../src/CharTwo/DegreeTableC.lean#L893). |
| \(B_n\) | [`cascadeB`](../src/CharTwo/DegreeTableB.lean#L454) gives [\(2\lceil i/2\rceil\) off the spin node and \(\lceil n/2\rceil\) there](../src/CharTwo/DegreeTableB.lean#L1262). [Opposition](../src/CharTwo/DegreeTableB.lean#L1356) fixes all nodes. |
| \(D_n\) | [`cascadeD`](../src/CharTwo/DegreeTableD.lean#L327) gives [\(2\lceil i/2\rceil\) off the spin nodes and \(\lfloor n/2\rfloor\) at both](../src/CharTwo/DegreeTableD.lean#L901). [Opposition](../src/CharTwo/DegreeTableD.lean#L959) swaps the spin nodes just for odd \(n\). |

## Lines 3505–3527. Exceptional systems

[`fundDegree`](../src/CharTwo/DegreeTableBase.lean#L576) takes components
of the sum of the cascade **coroots**. The
[cascade certificate](../src/CharTwo/DegreeTableCheck.lean#L555)
is checked in Lean. The strings are finite sets of coefficient vectors
in the table's node order. The order of listing mutually perpendicular
roots has no significance.

| Type | Coroot strings and computed degrees | Other checks |
|---|---|---|
| \(E_6\) | [122321, 101111, 001110, 000100](../src/CharTwo/DegreeTableE6.lean#L104) give [(2,2,4,6,4,2)](../src/CharTwo/DegreeTableE6.lean#L143). | [Exact perpendicular root sets and subdiagrams](../client/PhaseTwo/ManuscriptDegreesSubsystems.lean#L20) give \(A_5,A_3,A_1\). [Opposition](../src/CharTwo/DegreeTableE6.lean#L155) exchanges 1 with 6 and 3 with 5. |
| \(E_7\) | [2234321, 0112221, 0112100, 0100000, 0010000, 0000100, 0000001](../src/CharTwo/DegreeTableE7.lean#L120) give [(2,5,6,8,7,4,3)](../src/CharTwo/DegreeTableE7.lean#L157). | [Trivial opposition](../src/CharTwo/DegreeTableE7.lean#L169). |
| \(E_8\) | [23465432 followed by the zero-extended \(E_7\) coroots](../client/PhaseTwo/ManuscriptDegreesSubsystems.lean#L37) gives [(4,8,10,14,12,8,6,2)](../src/CharTwo/DegreeTableE8.lean#L314). | [Perpendicular subsystem and cascade](../src/CharTwo/DegreeTableE8.lean#L253), [trivial opposition](../src/CharTwo/DegreeTableE8.lean#L358). |
| \(F_4\) | [2321, 0111, 0110, 0100](../src/CharTwo/DegreeTableF4.lean#L128) give [(2,6,4,2)](../src/CharTwo/DegreeTableF4.lean#L154). | [Roots 2342, 0122, 0120, 0100](../src/CharTwo/DegreeTableF4.lean#L111), [trivial opposition](../src/CharTwo/DegreeTableF4.lean#L166). |
| \(G_2\) | [12, 10](../src/CharTwo/DegreeTableG2.lean#L87) give [(2,2)](../src/CharTwo/DegreeTableG2.lean#L106). | [Roots 32, 10](../client/PhaseTwo/ManuscriptDegreesSubsystems.lean#L35), [trivial opposition](../src/CharTwo/DegreeTableG2.lean#L118). |

## Lines 3529–3533. The first odd degree

The [integral fundamental-weight condition](../src/CharTwo/DegreeTableBridge.lean#L389)
is obtained for semisimple simply connected groups by
[`ManuscriptMinuscule.weights`](../client/PhaseTwo/ManuscriptMinusculeWeightLattice.lean#L24).
[`generators` through `generator_degree`](../client/PhaseTwo/ManuscriptDegreesGenerators.lean#L50)
identify \(\Lambda\) additively with nonnegative tuples on opposition
orbits and compute degrees of the unit generators.
[`first_odd_iff`](../client/PhaseTwo/ManuscriptDegreesGenerators.lean#L82)
is an equivalence with the least odd generator degree.
[`FirstOdd` and `OnlyEven`](../client/PhaseTwo/ManuscriptDegreesOdd.lean#L42)
specify actual nonvanishing and vanishing of cohomology for **both**
the Ext and cup gradings.

* [`type_A` through `type_D`](../client/PhaseTwo/ManuscriptDegreesClassical.lean#L20)
  give degree one for \(C_n\), \(A_1\) and \(B_2\). For \(j\ge 1\)
  they give \(2j+1\) in \(A_{4j+1}, B_{4j+1}, B_{4j+2}, D_{4j+2}\).
  The congruence tests give only even cohomology in the remaining ranks.
* [`type_E6` through `type_G2`](../client/PhaseTwo/ManuscriptDegreesExceptional.lean#L23)
  give degree three in \(E_7\) and only even cohomology for the other
  four exceptional types.

The conclusion is by based type, covering all rows and ranks in the
printed list. An abstract classification theorem deriving that list
from simplicity alone is outside these statements.
