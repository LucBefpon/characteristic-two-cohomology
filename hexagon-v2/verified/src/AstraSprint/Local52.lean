import CharTwo.FlagComparison
import CharTwo.DerivedEvaluation
import CharTwo.LocalNilOrbit

/-!
# The local-domain assertion in Hexagon v1, Lemma 5.2

The local ring is the stalk of the actual first-kernel self-Ext algebra.
We mark it by evaluating polynomial representatives, independently of
the global evaluation isomorphism. The direct root-vector calculation
uses the residual induction and the orbit family. The all-point corollary
uses the global theorems. No claim about an étale chart is made here.
-/

namespace CharTwo.Hexagon.Local52
noncomputable section
open AffineGroup AffineGroup.Flag.Data Local
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}

/-- The actual point of the self-Ext spectrum associated to a square-zero vector. -/
def extPoint (x : G.lie) (hx : G.rsq x = 0) : G.FirstExt →ₐ[K] K :=
  (rootPoint x hx).comp G.extComparison.toAlgHom

theorem extPoint_cycle (x : G.lie) (hx : G.rsq x = 0) (z : G.polyD.cycles) :
    extPoint x hx (G.extComparison.symm (G.polyD.cls z)) = G.model.atVector x z.val := by
  change rootPoint x hx (G.extComparison (G.extComparison.symm (G.polyD.cls z))) = _
  rw [AlgEquiv.apply_symm_apply, rootPoint_cls]

theorem extPoint_eval (red : G.Reductive) (x : G.lie) (hx : G.rsq x = 0)
    (z : G.FirstExt) : extPoint x hx z = coneEval x hx (red.extEvaluation z).val := by
  exact (coneEval_evalH x hx (G.barExt.symm z)).symm

theorem maximal_iff (x : G.lie) (hx : G.rsq x = 0) (z : G.FirstExt) :
    z ∈ maximal (extPoint x hx) ↔ G.extComparison z ∈ Vertex.pointIdeal (G.poly_zeroOf x hx) :=
  Iff.rfl

set_option maxHeartbeats 600000 in
/-- Comparison on local rings at precisely the same marked point.
Its behavior on the images of global classes is `Local.localEquiv_apply`. -/
def stalkEquiv (x : G.lie) (hx : G.rsq x = 0) :
    At (extPoint x hx) ≃ₐ[K] G.PolyLocal x hx :=
  localEquiv (K := K) (A := G.FirstExt) (B := G.polyD.H) G.extComparison
    (maximal (extPoint x hx)) (Vertex.pointIdeal (G.poly_zeroOf x hx)) (maximal_iff x hx)

variable [IsAlgClosed K] (d : F.Data) (red : G.Reductive)

section Direct
include d red

/-- Root vectors require no extra square-zero hypothesis. -/
theorem root_square {x : G.lie} (h : F.T.RootVector x) : G.rsq x = 0 := by
  let := red.domain
  obtain ⟨rank, hd⟩ := root_structure K G red F d
  obtain ⟨a, ha, _, g, c, _, he⟩ := (rank.spaces hd).dominant_multiple h
  rw [he, ← G.model_rsq, G.model.squareMap_smul, G.model_rsq, localAd_sq,
    (rank.rootGroups hd).vectors_square ha, map_zero, smul_zero]

/-- The induction supplies the residual bound. A cascade family through a
highest root, then commuting planes and conjugation, give the lower bound
at every root. No global domain or dimension theorem for this group is used. -/
theorem root_local {x : G.lie} (hx : G.rsq x = 0) (h : F.T.RootVector x) :
    IsDomain (G.PolyLocal x hx) ∧ ringKrullDim (G.PolyLocal x hx) = ↑d.D := by
  let := red.domain
  obtain ⟨rank, hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  have hb := rank.residual red hd
  obtain ⟨b, hb', _⟩ := hs.dominant_position h
  obtain ⟨a, ha, hc⟩ := p.commuting_cascade hs.support ⟨b,hb'⟩
  obtain ⟨l, hi⟩ := p.separate hs.support hd
  have strong := hs.support.strong p
  have hv := p.cascadeVector strong
  have hz := (p.curve strong).tangent_rsq
  have hr := (hs.lattice rank.central).rank (hs.longestRepresentative rank.central).involutive
  let := ParameterSpace.domain K ↥d.roots ↥d.cascade
  let := ParameterSpace.finite K ↥d.roots ↥d.cascade
  have low := (p.chart l p.vectors hv hs.support.positive hr hi).lower hz
  have lies := all_roots hv hz ha (hi.nz ha) hc hb low x hx h
  obtain ⟨dom, dim, _⟩ := lies.equality (hb x hx h) low
  exact ⟨dom, dim⟩

/-- Exact dimension formula for the centralizer quotient at each root vector. -/
theorem root_residual {x : G.lie} (hx : G.rsq x = 0) (h : F.T.RootVector x) :
    IsDomain (G.quotientD x hx red.smooth).H ∧
    ↑(Module.finrank K (LinearMap.range (G.model.ad x))) +
      ringKrullDim (G.quotientD x hx red.smooth).H = ↑d.D := by
  obtain ⟨rank, hd⟩ := root_structure K G red F d
  have hb := rank.residual red hd x hx h
  let := hb.1
  exact ⟨hb.1, le_antisymm hb.2
    ((root_local d red hx h).2.ge.trans (G.local_bound x hx red.smooth))⟩

/-- Cochain orders at the root give the polynomial extension of residual
cohomology with the new variables of weight two. -/
theorem root_graded {x : G.lie} (hx : G.rsq x = 0) (h : F.T.RootVector x) :
    letI : CommRing (MvPolynomial (G.centralizerOperator x hx).U (G.quotientD x hx red.smooth).H) :=
      outerCommRing (G.centralizerOperator x hx).U (G.quotientD x hx red.smooth).H
    letI : Algebra K (MvPolynomial (G.centralizerOperator x hx).U (G.quotientD x hx red.smooth).H) :=
      AffineGroup.outerAlgebra K (G.centralizerOperator x hx).U (G.quotientD x hx red.smooth).H
    GradedAt (A := G.polyD.H) (K := K) (L G.polyD (cochainIdeal (G.lieBasis.repr x)))
      (Vertex.pointIdeal (G.poly_zeroOf x hx))
      (Weighted (I := (G.centralizerOperator x hx).U) (G.quotientD x hx red.smooth)) := by
  obtain ⟨dom, dim⟩ := root_residual d red hx h
  exact (G.local_equality x hx red.smooth
    (dim.le.trans (root_local d red hx h).2.ge)).2

/-- Root-vector input of the reduction in v1, in the actual Ext stalk. -/
theorem root_ext {x : G.lie} (h : F.T.RootVector x) :
    IsDomain (At (extPoint x (root_square d red h))) ∧
    ringKrullDim (At (extPoint x (root_square d red h))) = ↑d.D := by
  have hx := root_square d red h
  obtain ⟨dom, dim⟩ := root_local d red hx h
  let e := stalkEquiv x hx
  exact ⟨Function.Injective.isDomain e e.injective, e.toRingEquiv.ringKrullDim.trans dim⟩

end Direct

section Global
include d red

/-- A post-comparison consequence at all closed points, including the vertex. -/
theorem closed_ext (M : Ideal G.FirstExt) [M.IsMaximal] :
    IsDomain (Localization.AtPrime M) ∧ ringKrullDim (Localization.AtPrime M) = ↑d.D := by
  let := red.ext_ring.domain
  let := red.ext_ring.finite
  have dim : ringKrullDim G.FirstExt = ↑d.D :=
    G.barExt.symm.toRingEquiv.ringKrullDim.trans (d.both red).2.cohomology_dimension
  exact ⟨inferInstance, (closed_point_dim K M).trans dim⟩

/-- In particular this holds for every square-zero vector, hence at every
cascade point, independently of any choice of Weyl involution or representative. -/
theorem square_zero_ext (x : G.lie) (hx : G.rsq x = 0) :
    IsDomain (At (extPoint x hx)) ∧ ringKrullDim (At (extPoint x hx)) = ↑d.D :=
  closed_ext d red (maximal (extPoint x hx))

end Global
end
end CharTwo.Hexagon.Local52

#print axioms CharTwo.Hexagon.Local52.extPoint_cycle
#print axioms CharTwo.Hexagon.Local52.extPoint_eval
#print axioms CharTwo.Hexagon.Local52.maximal_iff
#print axioms CharTwo.Hexagon.Local52.stalkEquiv
#print axioms CharTwo.Hexagon.Local52.root_square
#print axioms CharTwo.Hexagon.Local52.root_local
#print axioms CharTwo.Hexagon.Local52.root_residual
#print axioms CharTwo.Hexagon.Local52.root_graded
#print axioms CharTwo.Hexagon.Local52.root_ext
#print axioms CharTwo.Hexagon.Local52.closed_ext
#print axioms CharTwo.Hexagon.Local52.square_zero_ext
