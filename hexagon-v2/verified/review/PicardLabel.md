# Corollary 10.3 · The prescribed open label

The first paragraph of Corollary 10.3 in `cohomology.tex` (3058–3070) fixes a simply connected cover of the derived group, the torus above the ambient torus, and the open Weyl label $w$ in the ambient group. The [earlier orbit theorem](../client/PhaseTwo/ManuscriptLineAll.lean#L36) produces a cover and, for each orbit, an upstairs normalizer. [corollary10_3_label](../client/PhaseTwo/ManuscriptPicardLabel.lean#L70) proves the formulas for **any prescribed cover, ambient flag and open label**. It chooses the compatible flag and restriction of characters on the cover once for all the paired orbits.

## Hypotheses and choices

Work over an algebraically closed field of characteristic two, with affine groups of finite type and $G$ connected reductive. Write $H$ for the ambient flag, $T$ for its torus, $F$ for the flag on the cover and $\widetilde T$ for its torus. The input [SchemeCover](../src/PhaseTwo/DerivedCoverDef.lean#L24) has simply connected reductive source and is a [finite faithfully flat central isogeny](../src/CharTwo/CentralIsogeny.lean#L73) onto $G_{\rm der}$. [exists_based](../src/PhaseTwo/DerivedCoverSimple.lean#L38) also establishes existence for the given ambient flag data. Lean uses $\rho$ for the covering map and $\kappa$ for the manuscript's Weyl vector.

[Compatible](../client/PhaseTwo/ManuscriptPicardLabel.lean#L34) identifies $\widetilde T$ with the inverse image of $T$ under the composite to $G$. The proof [lifts conjugation modulo the center](../client/PhaseTwo/ManuscriptPicardLabelTorus.lean#L35) and [aligns the positive Borels](../client/PhaseTwo/ManuscriptPicardLabelFlags.lean#L56). Both the [restriction map and the inverse image](../client/PhaseTwo/ManuscriptPicardLabelTests.lean#L43) are checked over all commutative test algebras, including nonreduced ones. [Compatible.torus_eq](../client/PhaseTwo/ManuscriptPicardLabel.lean#L50) gives equality on all such algebras for any maximal torus above the specified one.

## The label and the formula

For each $x$ in the restricted nullcone, the paired group orbit is represented by `expPoint red x`. The theorem proves existence of a label and applies to every $y,w$ satisfying both conditions below.

* [Implements](../src/CharTwo/CascadeGauss.lean#L14) says that $y$ acts on $X^*(T)$ as $w$, using conjugation $t\mapsto y^{-1}ty$ to pull back characters.
* [OpenCell](../src/PhaseTwo/RepOpenLabel.lean#L32) says that $ByB$ meets the open Borel conjugation orbit in the paired class. [OpenAt](../src/PhaseTwo/RepOpen.lean#L25) witnesses openness by a principal open neighborhood within the class. The cell representative $y$ need not itself be an involution.

[Aligned.label](../client/PhaseTwo/ManuscriptPicardLabelOpen.lean#L55) identifies the action projected from the open normalizer upstairs with this prescribed $w$ by [uniqueness of the cell label](../src/PhaseTwo/RepOpenLabel.lean#L55). For the character restriction $j:X^*(T)\to X^*(\widetilde T)$, [action](../client/PhaseTwo/ManuscriptPicardLabelAction.lean#L58) proves $jw=vj$ for the upstairs Weyl action $v$. [Aligned.unique](../client/PhaseTwo/ManuscriptPicardLabelUnique.lean#L33) proves uniqueness even among integral lattice automorphisms, using finite index of the root lattice. When $y$ itself is an open normalizer in the paired orbit, [Aligned.lift](../client/PhaseTwo/ManuscriptPicardLabelLift.lean#L31) gives an open involution upstairs mapping exactly to $y$.

[Formula](../client/PhaseTwo/ManuscriptPicardLabelFormula.lean#L32) combines these comparisons with [PicPaired](../client/PhaseTwo/ManuscriptLinePaired.lean#L44). The Lie normalization has trivial Picard group. The group normalization has Picard group isomorphic to the natural characters of [the intersection](../client/PhaseTwo/ManuscriptOrbitTranslationMinors.lean#L40) of $C=\ker\rho$ with $(1-v)\widetilde T$. The latter subtorus is [cut out by the fixed characters](../src/Extension/OrbitGeometry.lean#L3164). This description keeps the full subgroup scheme in the formula.

[Aligned.roots](../client/PhaseTwo/ManuscriptPicardLabelRoots.lean#L81) proves that $j$ bijects the positive roots and preserves their sum. Thus $2\kappa=j(\sum_{\alpha>0}\alpha)$ uses exactly the chosen chamber. The canonical module maps to the restriction of $\kappa$ on every test algebra. [PicFull](../client/PhaseTwo/ManuscriptLinePaired.lean#L72) also gives the character group of $C[2]$ for the full involution variety.

The [section 10 inventory](Sections10-12.md) describes the affine module presentation. The [unipotent variety review](Springer.md) and [geometric Springer fibre review](Picard.md) treat the separate arbitrary-prime assertion at 3072–3080.
