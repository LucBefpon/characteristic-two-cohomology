# Reading the comparison theorems

Start with the [v2 index](../Index.md) for the base results. The comparisons use explicit models. [Printed types](evidence/signatures.log) expose implicit arguments but may abbreviate terms with `⋯`. Check hypotheses in the sources. Signature counts do not measure coverage.

Unless indicated, take a connected reductive group over an algebraically closed field *k* of characteristic two.

## The four main theorems

| Location | What to inspect | Scope |
| --- | --- | --- |
| A and 7.5 | [Derived fixed vectors](src/RatBridge.lean#L44), [evaluation and symbols](src/RatTheoremA.lean#L47), [Yoneda product](src/RatNormalization.lean#L104), [coaction](src/RatAction.lean#L55), [splitting](src/ChoiceBridgeSplitting.lean#L112) | Any field of characteristic two. For the trivial G₁-module *k*, conjugation on regular cocycles gives the coaction. The base supplies compatibility with central isogenies and geometric Levi restrictions. |
| B | [Induction](src/IndBChartInduction.lean#L108), [filtrations](src/IndBChartFiltration.lean#L82), [subquotients](src/IndBChartQuotient.lean#L76) | Sections satisfy f(gb) = χ(b)⁻¹f(g) for the opposite Borel. Both untwists have [U-invariants](../verified/verification/audit/Statements.log#L967) k[Λ], where Λ consists of self-dual dominant weights λ = −w₀λ. This alone gives no module self-duality. |
| C | [Marked points](src/MarkBridgeTheoremC.lean#L38), [interval](src/MarkBridgeRepresentative.lean#L109), [completions](src/MarkBridgeInterval.lean#L159) | Fix paired closures and a closed nonvertex group-side point with its Lie partner on the graph. Varieties and invariant spectra use [centrally isogenous residual groups](src/MarkBridgeRepresentative.lean#L60). Each étale chart gives its own completed product model. No isomorphism of paired ordinary stalks is claimed. See the base for the vertex and for tangent comparisons between varieties. |
| D | [Combined v2 theorem](../verified/client/PhaseTwo/ManuscriptArticle.lean#L73), [field scope](../README.md) | For the full varieties, (4) ⇔ (6) holds over any characteristic-two field using absolute types. The six-way equivalence and both relative Frobenius postcompositions use algebraic closedness. |

## Section 8 and the order of choices

**For each marked orbit, one source splitting must work for every eligible embedding.**

1. Use the [quotient by the reduced stabilizer](src/QuotAtlasConclusion.lean#L20) as the open. It maps to the orbit for the full scheme stabilizer. See the [dense](src/QuotAtlasDense.lean#L74), [paired](src/QuotAtlasPaired.lean#L86) and [arbitrary involution](src/QuotAtlasPaired.lean#L101) cases.
2. Fix the flag and root data. The [simultaneous choice](src/FrobBridgeMain.lean#L35) fixes the ambient splittings before all marks and supplies the witnesses for each mark before any target. The [two 8.6 applications](src/JointEightWitnesses.lean#L22) use the Lie and group sides of [one realized pair](src/FrobBridgeRealize.lean#L59). For 8.1 the [dense application](src/JointEightWitnesses.lean#L41) uses [the common extension theorem](src/JointEightExtension.lean#L27) to obtain [splitting and compatibility](src/FrobBridgeAtTarget.lean#L23).
3. In 8.6 the [B-canonical splitting](src/JointEightTheorem.lean#L26) extends uniquely along each eligible immersion, preserving ideals of closed G(k)-stable sets and B(k)-stable prime divisors. Reduced G(k)-orbit closures are normal.
4. For [global F-regularity](src/ProjBridgeGlobal.lean#L17), give a [surjective open immersion](src/JointEightProjective.lean#L39) from that same target onto an integral projective locus.

Use an irreducible locally ringed *k*-space with reduced, integrally closed stalks, [finite-type affine neighborhoods](src/TargetBridgeNeighborhood.lean#L59) and closed diagonal image. Supply products tested on affine sources, the action map (p, g) ↦ g⁻¹p for a [left action](src/TargetBridgeQuotient.lean#L22), and a [specified equivariant open immersion](src/TargetBridgeEquivariance.lean#L40). Applying this model to schemes in another formalism requires identifying these data.

## Later applications

| Location | What to inspect | Scope |
| --- | --- | --- |
| 10.1 | [Local cohomology](src/CanonicalOrbitLocal.lean#L53), [duality](src/CanonicalOrbitDuality.lean#L93), [canonical module](src/CanonicalOrbitPaper.lean#L43), [relative forms](src/ChoiceBridgeOrbit.lean#L95) | For the Lie normalization $S_y$, relative duality uses $R_y^2 \subseteq S_y$ and the fiber functional uses $S_y \subseteq R_y = k[G/J_y]$. Absolute [Cartier operators](src/ChoiceBridgeCartier.lean#L106) agree up to multiplication of the input by a unit. The Gorenstein conclusion for $S_y$ assumes Cohen–Macaulayness. |
| 10.3 | [Reduced unipotent variety](src/SpringerGeometricPicard.lean#L53), [universal property](src/SpringerUniversalComparison.lean#L81), [normalized orbit closures](src/SpringerOrbitPicard.lean#L82) | Over any field of positive characteristic the unipotent theorem supplies the simply connected cover of the derived group. Test the unipotent radical over algebraically closed extensions. The Picard group identifies with the *k*-characters of the kernel’s identity component. For paired orbits, supply a cover and flag data over algebraically closed *k* of characteristic two. |
| 10.4 | [Graph-cone rule](src/Chow104.lean#L4335), [nonzero pullback](src/Chow104.lean#L5148) | For G₂, Spin₇ or Spin₈, pullback on CH³ to the test threefold over k(a,b) is nonzero. The cone rule agrees with moving modulo principal divisors. No general refined pullback is claimed. |
| 11.1 | [Complex realization](src/RealizationCorollary.lean#L37), [comparison](src/RealizationComparison.lean#L31) | Realize the given based root datum over ℂ. Forms for λ in Λ use the v2 sign calculation. Compare two matches of that datum over one algebraically closed characteristic-zero field. Both coordinate rings must be finite-type domains. Pinnings determine a unique isomorphism respecting the matches. |
| 12.4 | [Clifford definition](src/SpinCliffordGroup.lean#L21), [Spin functor](src/SpinCliffordFunctor.lean#L105), [vector map](src/SpinCliffordComparison.lean#L64), [rank loci](src/SpinSchemeRank.lean#L26), [corollary](src/SpinFinal.lean#L57) | Use the split form in dimension m = 2n or 2n+1, m ≥ 3. Spin consists of even elements that normalize the vector subspace and have reversal as inverse. For orbit preimages take 1 ≤ r ≤ n, with r even for even m. For Spin → SO, [lifts exist fppf locally](src/SpinFinal.lean#L90) but [can fail over dual numbers](src/SpinCliffordScheme.lean#L106). |

The [full import](src/SupplementChecks.lean) includes [ProjBridgeEvidence](src/ProjBridgeEvidence.lean#L11) and [JointEightWitnesses](src/JointEightWitnesses.lean#L22). Their `#check` commands display types without declaring new theorems.
