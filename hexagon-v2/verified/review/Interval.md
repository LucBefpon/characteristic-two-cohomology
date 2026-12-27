# Corollary 9.4 · Restricting all four local models

The claim at TeX 2659–2665 concerns the **same chart before and after restriction**, for a given inclusion of orbit closures. The earlier [four products](../src/PhaseTwo/EtaleNeighborhoodProductsDef.lean) record the local models of the closures. Those statements alone do not specify that the maps on the closures are pullbacks of ambient maps. [`corollary_9_4`](../client/PhaseTwo/ManuscriptInterval.lean#L45) proves this stronger reading in all four entries of equation (models), TeX 2470–2478.

## Inputs and labels

The context is a reductive affine group of finite type over an algebraically closed field of characteristic two. [`any_pair`](../client/PhaseTwo/ManuscriptIntervalCascade.lean#L73) supplies a flag and root datum and applies to every pair of orbits. The hypothesis can be membership of the marked point in the larger Lie closure or the corresponding group closure. With any fixed datum, [`geometric`](../client/PhaseTwo/ManuscriptIntervalGeometric.lean#L54) accepts containment of the actual ideals in the opposite order. [`group_geometric`](../client/PhaseTwo/ManuscriptIntervalGeometric.lean#L71) starts with any two group points squaring to one.

[`Applies`](../client/PhaseTwo/ManuscriptIntervalGeometric.lean#L44) supplies both [paired indices](../src/PhaseTwo/CReview.lean#L35), the inclusion \(I\subseteq J\), and an open normalizer for the smaller orbit. It also gives the result for **every** such normalizer \(n\) implementing \(w\) and conjugate to the exponential of the chosen Lie mark. [`at_cascade`](../client/PhaseTwo/ManuscriptIntervalCascade.lean#L47) takes a specified open normalizer on the larger closure, constructs its moving Levi and gives the result for each of its cascades \(X_w\), proving existence of the parameters.

[`Models`](../client/PhaseTwo/ManuscriptIntervalModels.lean#L45) identifies \(w=w_0w_J\) and the larger label \(v=w_0w_I\). It constructs the anti-fixed torus, its transverse centralizer, the fixed group \(M\) of conjugation by \(n\) there and the quotient \(Q=M'\) of the centralizer by that torus. It retains the central isogeny \(M\to Q\), the root data, both lattice maps, and the [matched open representatives](../src/PhaseTwo/IntervalNested.lean#L50). The two residual simple systems correspond to \(J\). The residual actions on both lattices are explicitly related to \(w_Jw_I\) by restriction and projection. The two paired residual points in the conclusion label the actual closures.

## The four maps

[`Charts`](../client/PhaseTwo/ManuscriptIntervalCharts.lean#L51) gives the following four diagrams for those same data. In the model columns take a product with \(\mathbb A^{p(w)+r(w)}\), marked at zero. Here \(Z\) denotes the larger closure on the indicated side and \(Z_u\) the residual closure for \(u=w_Jw_I\) in the indicated group.

| Ambient scheme and mark | Ambient model and mark | Closed scheme | Closed model |
|---|---|---|---|
| Involutions of \(G\) at \(n_w\) | Involutions of \(M'\) at 1 | \(Z\) | \(Z_u\) in \(M'\) |
| Restricted nullcone of \(G\) at \(X_w\) | Restricted nullcone of \(M'\) at 0 | \(Z\) | \(Z_u\) in \(M'\) |
| \(\operatorname{Spec}\mathcal T_G\) at \(n_w\) | \(\operatorname{Spec}\mathcal T_M\) at 1 | Group invariant spectrum of \(Z\) | Group invariant spectrum of \(Z_u\) in \(M\) |
| \(\operatorname{Spec} H_G\) at \(X_w\) | \(\operatorname{Spec} H_M\) at 0 | Lie invariant spectrum of \(Z\) | Lie invariant spectrum of \(Z_u\) in \(M\) |

[`Marked` and `marked_origin`](../client/PhaseTwo/ManuscriptIntervalPointed.lean#L45) identify the points by evaluation in the ambient rings. [`tateRes_apply` and `extRes_apply`](../client/PhaseTwo/ManuscriptIntervalMarks.lean#L37) identify restriction of the Tate and first-kernel Ext algebras with ordinary restriction of the evaluated functions. [`Four`](../client/PhaseTwo/ManuscriptIntervalFour.lean#L41) also retains the compatible bar presentation of Lie cohomology.

## What is Cartesian

Write \(p:A\to B\) for the surjective restriction to the given closure or its invariant spectrum, and \(q:S\to T\) for the corresponding residual restriction after adjoining the affine coordinates. [`Restricts`](../client/PhaseTwo/ManuscriptIntervalProduct.lean#L27) uses the coefficient map on polynomials, so restriction leaves the affine variables unchanged. [`Diagram`](../client/PhaseTwo/ManuscriptIntervalDiagram.lean#L41) retains a common open chart for the model and its closed part, with two pullback squares.

[`AtMarks`](../client/PhaseTwo/ManuscriptIntervalPresented.lean#L40) retains a [single principal-open square](../client/PhaseTwo/ManuscriptIntervalPresentation.lean#L24) in each entry, as well as both [`SchemeModelAt`](../src/PhaseTwo/EtaleNeighborhoodPrincipal.lean#L48) assertions. In coordinate algebras it is

\[
\begin{array}{ccc}
 A_a &\longrightarrow& S_d\\
 \downarrow && \downarrow\\
 B_{p(a)} &\longrightarrow& T_{q(d)} .
\end{array}
\]

The vertical maps are the localized restrictions. The [universal property](../src/CharTwo/VertexOrbitOpenCartesian.lean#L17) is tested against every commutative \(K\)-algebra. Thus the closed model is the scheme-theoretic inverse image on these opens, including nilpotent test points. Both horizontal maps have [finite presentation](../src/PhaseTwo/EtalePresentation.lean#L23), [unique lifting through nilpotent surjections](../src/PhaseTwo/EtaleOpen.lean#L21), faithful flatness and [Jacobian presentations](../src/PhaseTwo/EtaleNeighborhoodJacobian.lean#L43). The same mark on the closed source induces the two ambient marks.

## How compatibility is proved

* The [group construction](../client/PhaseTwo/ManuscriptIntervalGroupAll.lean#L33) uses the same parametrization in the full piece and the [ordinary restriction](../src/PhaseTwo/IntervalRestriction.lean#L44). For invariants it retains the [formula on functions](../client/PhaseTwo/ManuscriptIntervalGraph.lean#L43) and proves [naturality under restriction](../client/PhaseTwo/ManuscriptIntervalNatural.lean#L19) before passing to the [invariant chart](../client/PhaseTwo/ManuscriptIntervalInvariant.lean#L49).
* The [Lie induction](../client/PhaseTwo/ManuscriptIntervalLieInduction.lean#L49) keeps [commuting maps with simultaneous jet conditions](../client/PhaseTwo/ManuscriptIntervalSquare.lean#L26) through the single-root steps and products. [`paired_all`](../client/PhaseTwo/ManuscriptIntervalLieAll.lean#L37) includes the identity case. [`direct`](../client/PhaseTwo/ManuscriptIntervalLieDirect.lean#L59) transports the residual data along the group isomorphism. [Transfer](../client/PhaseTwo/ManuscriptIntervalTransfer.lean) preserves the ambient restrictions and evaluations.
* A [common denominator](../client/PhaseTwo/ManuscriptIntervalKernel.lean#L27) kills the excess kernel near the mark. [`pullback`](../client/PhaseTwo/ManuscriptIntervalPullback.lean#L30) gives the universal property after shrinking. [`restrict_cartesian`](../client/PhaseTwo/ManuscriptIntervalSingle.lean#L48) preserves that property when both ambient opens are reduced to single principal opens.

The quantifiers allow a chart for each inclusion in each entry of (models). No compatibility is asserted for independently prescribed charts, or for a single choice serving every larger closure simultaneously. The tangent assertions following (models) belong to [Corollary 9.1](../client/PhaseTwo/ManuscriptOrbitModelsAll.lean).
