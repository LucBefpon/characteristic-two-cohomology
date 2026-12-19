import CharTwo.VertexCartanPairing
import CharTwo.CartanFinite
import CharTwo.CascadeAssembly
import CharTwo.LocalCommuting

/-!
# Dimension before the vertex and comparison with the exact pairing

The section ring has dimension equal to that of the reduced cone,
by the same polynomial normalization. The height comparison on
sections transfers this dimension to the Cartan algebra. No comparison
through the vertex enters the dimension calculation.
-/

noncomputable section
namespace CharTwo

open Vertex
set_option autoImplicit false

variable {K A ι : Type} [Field K] [IsAlgClosed K] [CharP K 2]

namespace Vertex

theorem dimension_puncture [Fintype ι] [DecidableEq ι] {D : Differential K (Poly ι K)}
    [IsDomain D.Cone] [IsReduced ↥(Puncture D)] (h : Quadratic D) (hd : TwoDirections D) :
    ringKrullDim ↥(Puncture D) = ringKrullDim D.Cone := by
  obtain ⟨hf,hdom⟩ := sections_finite h hd
  obtain ⟨σ,hσ,_,w,hw⟩ := normalize_cone h hd
  obtain ⟨r,hr⟩ := section_system_of_normalization h (noNegative_of_finite h) hd hw
  exact (finite_embedding_dim (MvPolynomial.aeval (R := K) r).toRingHom hr.injective hr.finite).trans
    (finite_embedding_dim (MvPolynomial.aeval (R := K) w).toRingHom hw.2.1 hw.2.2).symm

end Vertex

namespace AffineGroup
variable [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Arc
variable [IsDomain A] [IsReduced ↥(Puncture G.polyD)] {c : G.Arc K}
    {e : d.Expansion} {B : BigCell d.boundedWeights} {o : BigCell.Opposition e.doubled}
    (D : B.Ordinary o) (h : B.TestOrbit c) (s : G.Smooth)
    (di : c.Dilates d) (a : d.OrbitData ((G.coneAction s).stabilizer c.coneVelocity))

include D h di a in
theorem cartan_dimension [Algebra.FiniteType K d.Cartan] [IsDomain d.Cartan] (w : d.Representative)
    (hf : Module.Finite K (d.nabla 0)) : ringKrullDim d.Cartan = ringKrullDim G.Cone := by
  let : IsDomain G.polyD.Cone := Function.Injective.isDomain c.orbit.coneVelocity h.dense.dominant
  obtain ⟨X,hx⟩ := c.section_rational h.tangent s h.dense.dominant
  have p := sectionPeaks h s X hx a
  have full := sections_full D h s X hx p
  have he := (p.heightIso full).dimension e hf
  have hd := dimension_puncture G.model.quadratic (di.scales.directions w e h.tangent)
  exact he.symm.trans ((Untwist.of K _).ringKrullDim.symm.trans hd)

end Arc

namespace Flag.Data.OrdinaryData
variable (p : d.OrdinaryData) (h : p.parameters.RootSpaces) (hr : d.NoDouble)
    (hn : p.representative.n = p.parameters.n) (red : G.Reductive)
    (hnon : d.roots.Nonempty) (ht : F.T.SelfCentralizing) (hb : F.T.RootBounds red.smooth d.D)

include h hr hn hnon ht hb

theorem dimension_of_roots : ringKrullDim d.Cartan = d.D := by
  let := red.domain
  let := d.cartan_domain red
  let := p.cartan_finiteType h ht hr
  let strong := h.support.strong p.parameters
  obtain ⟨a,ha,hc⟩ := p.parameters.commuting_cascade h.support hnon
  obtain ⟨l,hi⟩ := p.parameters.separate h.support hr
  have geo := p.offzero strong ha hi red.smooth ht hc hb
  let := puncture_reduced geo.reduced.charts
  have hv := p.velocity_ne strong ha hi
  have test := p.test_of_norm (p.dilates strong) (p.fixed strong red.smooth) hv
    (strong.cell p.cell hn) geo.dense
  exact (Arc.cartan_dimension p.ordinary test red.smooth (p.dilates strong)
    (p.orbit strong red.smooth geo) p.representative (p.finite 0)).trans geo.cone_dimension

theorem pairing_of_roots : Free.RegularPairing K d.degreePart := by
  let := red.domain
  exact p.cartan_pairing h hr ht red.smooth (p.dimension_of_roots h hr hn red hnon ht hb)

theorem comparison_of_roots : G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  let := red.domain
  let := p.cartan_finiteType h ht hr
  obtain ⟨a,ha,hc⟩ := p.parameters.commuting_cascade h.support hnon
  obtain ⟨l,hi⟩ := p.parameters.separate h.support hr
  exact p.theorems (h.support.strong _) hn red (p.pairing_of_roots h hr hn red hnon ht hb)
    ha hi ht hc hb

end Flag.Data.OrdinaryData
end AffineGroup
end CharTwo
