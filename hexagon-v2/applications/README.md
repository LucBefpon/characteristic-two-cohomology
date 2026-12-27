# Geometric applications in characteristic two

[GeometricApplications](src/GeometricApplications.lean) imports the [Section 8 examples](../examples/README.md) and [six proof families](ORDER.txt). For the [geometric applications](../comparisons/GUIDE.md), take a connected reductive affine group $G$ of finite type over an algebraically closed field $k$ of characteristic two.

[Reproduction guide](REPRODUCE.md) · [Axiom and dependency checks](evidence/axioms.log) · [Build ledger](evidence/checked.json)

AI agents developed these formal proofs. The statements below use the [comparison models and hypotheses](../comparisons/GUIDE.md). A fresh Lean kernel replay checked this import. The earlier four export checks do not cover it.

## Dense and paired orbits

Given flag data, the [simultaneous embedding theorem](src/EveCommon.lean#L19) fixes compatible operators on the untwisted Tate and cup rings and the [untwisted invariants of the cone and involutions](../comparisons/src/FrobBridgeInvariant.lean#L53). They cover all root-group choices for the dense orbit and all Lie marks $x$ with $x^{[2]}=0$. At a dense involution, [restriction from Tate via cup to group orbit invariants](src/EveCommonMarks.lean#L113) is an isomorphism intertwining the splittings.

Each source splitting is fixed before all embeddings. Its unique extension along each eligible immersion is $B$-canonical and preserves ideals of closed $G(k)$-stable sets and $B(k)$-stable prime divisors. [Precomposing with a matched isomorphism](src/EveCommonTransport.lean#L283) preserves the extension on the same target. In the [paired cases](../examples/JointEightOrbits.lean#L23) reduced orbit closures are normal. A surjective open immersion from that target onto an integral projective locus gives global $F$-regularity.

## Schemes and equivariance

The [open $W=G/J_y$](../comparisons/src/QuotAtlasConclusion.lean#L20) uses the reduced stabilizer and covers the orbit for the full scheme stabilizer. The target $P$ is an irreducible [locally ringed $k$-space](../comparisons/src/TargetBridgeSpace.lean#L13) with finite-type affine neighborhoods, reduced integrally closed stalks and closed diagonal image. Supply the [product $P\times G$](../comparisons/src/TargetBridgeProduct.lean#L18) tested on affine sources, a left action written $a(p,g)=g^{-1}p$ and an open immersion $i:W\to P$. The [tensor model of $W\times G$](src/EveAffineUniversal.lean#L22) admits arbitrary locally ringed sources. Other scheme formalisms require identifying these data.

* **Affine tests.** For [locally affine sources](src/EveAffineRealize.lean#L89), natural maps on affine tests come from unique morphisms. [Field extensions](src/EveAffineCriterion.lean#L21) detect invariance of the open. [Equivariance](src/EveAffineCriterion.lean#L46) uses all commutative $k$-algebras, including nonreduced ones. A [second locally affine presentation](src/EveAffineTransfer.lean#L21) of the same universal quotient gives a unique isomorphism commuting with the maps from $G$.
* **Universal pair.** For the [marked quotient](src/EvePairMarked.lean#L26) $\pi:G\to W$, put $F=i\circ\pi$. Equivariance amounts to $a(F(x),g)=F(g^{-1}x)$ as morphisms on $G\times_k G$. The [comparison map](src/EvePairCriterion.lean#L38) $W\times G\to P\times G$ follows by [fppf descent](src/EvePairDescent.lean#L131) along $\pi\times1$. [Extending the splitting](src/EvePairExtension.lean#L28) still requires the immersion and target hypotheses.

## Picard groups

The [Lean statement for 10.3](src/EvePicard.lean#L43) constructs one simply connected cover of $G_{\mathrm{der}}$ with kernel $C$ for all flags. The reduced unipotent and involution varieties have Picard groups $X^\ast(C^\circ)$ and $X^\ast(C[2])$, respectively. For normalized paired closures they are $0$ on the Lie side and $X^\ast(C\cap(1-w)\widetilde T)$ on the group side, with lifted open label $w$. With a [prescribed flag](src/EvePicardMarked.lean#L48), each Lie mark fixes both Weyl actions and the character map for all matching involutions. Open normalizer representatives in that class lift to involutions. The canonical class corresponds to the restriction of $\rho$, the [product of simple-coroot coordinates](src/EvePicardWeight.lean#L72) over every test algebra.

## Spin and orthogonal rank loci

Use the split form in dimension $m=2n$ or $2n+1$, $m\ge3$, $1\le r\le n$, with $r$ even for even $m$. Negating the first $r$ coordinates gives orbits of [dimension $r(m-r)$](src/EveSpinDimension.lean#L91). Given a Clifford identification and a central isogeny, [choosing a chamber](src/EveSpinExact.lean#L95) preserves the torus, normalizer $g$, Weyl action $w$, chart and cocharacter. On a [fixed flag](src/EveSpinCriterion.lean#L75) the cascade matrix with prescribed product $g$ and the open label have separate tests.

The [vector model](src/EveSpinVector.lean#L31) supplies the [reference comparison](src/EveSpinOrbit.lean#L67) equating preimage and orbit ideals for both orientations. The [printed wedge](src/EveSpinWedge.lean#L131) uses the Borel opposite to the reference vector convention. For the reference Borel its involution has the [open class label](src/EveSpinOpposite.lean#L112) but lies outside the open $B$-orbit. For the aligned Borel an element of [$(B\cap L)(k)$](src/EveSpinIntersection.lean#L18), $L=Z_G((1+w)T)$, conjugates it to $g$. These [points are distinct](src/EveSpinConclusion.lean#L30). The [scheme image of $1-w$](src/EveSpinSigned.lean#L33) contains $\mu_2$. At $r=n$ pointwise lifting fails for a dual-number unit.

## Cartier on the dense open

[`Base.Splits`](src/EveCartierBase.lean#L112) gives $B$-canonicity and compatibility with $B$-stable prime divisors, identifying the [dense splitting](../examples/JointEightDense.lean#L83) with the [coordinated choice](src/EveCartierBase.lean#L161). The [multiplier](src/EveCartierDense.lean#L31) $z$ is the unique square root of the extremal product at $2\rho$. It equals $f_+f_-$ when $\rho$ is a character, as in the [semisimple simply connected case](src/EveCartierFrame.lean#L93).

For a canonical generator $\omega$ and $dx=a\omega$, $a\ne0$, let $L$ denote [coordinate Cartier](src/EveCartierCoefficient.lean#L42). The [nonzero scalar](src/EveCartierExact.lean#L38) $aL(z/a)$ is independent of coordinates. The [splitting normalized at one](src/EveCartierExact.lean#L69) sends each local section $s$ to $L(zs/a)/L(z/a)$ in the function field. The [top coefficient ratio](src/EveCartierResult.lean#L57) gives its square. [Central descent](src/EveCartierSheaf.lean#L100) projects the upstairs output to kernel weight zero.
