import ProjBridgeGlobal
import ProjBridgeDiagonal
import QuotAtlasEmbeddings
import QuotAtlasOpenMap

/-! Specialization of the actual quotient ledger. The target inputs are
standard projective charts, normality, an open immersion from the quotient
and the product maps with the equivariance test of QuotAtlas. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 165000

variable {K R A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {B : G.Flag}

/-- The quotient can be given with its own independent function field Q.
Neither a section ring nor an output about F-regularity occurs among
the tests on an embedding. -/
def ProjectiveEmbeddings (red : G.Reductive) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  ∀ (Q E Y ι : Type) [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q]
    [IsFractionRing R Q] [Field E] [Algebra K E] [TopologicalSpace Y] [Finite ι] [Nonempty ι]
    (P : GivenSheaf K E Y) (T : ι → Subalgebra K E) [∀ i, IsFractionRing (T i) E]
    [∀ i, IsIntegrallyClosed (T i)] (p : Coordinates T) (a : P.Cover T), p.Overlaps a →
    ∀ (F : RingedMap P.stalks (openRings K Q (charts j))) (hf : Topology.IsOpenEmbedding F.pt),
      StalkIso F →
      let O : Opens Y := ⟨Set.range F.pt,hf.isOpen_range⟩
      let w : O ≃ₜ zariski (charts j) := hf.isEmbedding.toHomeomorph.symm
      letI := productDomain red E
      letI : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
      ∀ f : ∀ i, PrimeSpectrum (T i ⊗[K] A) → Y,
        (∀ i, P.HasPullback (Product.source (T i) A) (f i)) →
        (∀ i, QuotAtlas.OnClosed X a w i (f i)) → ProjectiveConclusion p a

variable [IsAlgClosed K] {red : G.Reductive} {d : B.Data} {X : G.AlgebraAction R}
    {j : R →ₐ[K] A} {C : R →+ R}

theorem of_embeddings (h : Embeddings red d X j C (orbits X)) :
    ProjectiveEmbeddings red X j := by
  intro Q E Y ι _ _ _ _ _ _ _ _ _ _ P T _ _ p a hov F hf hs O w
  let := productDomain red E
  let : ∀ i, IsDomain (T i ⊗[K] A) := fun i => Product.chartDomain (T i) A
  intro f hp hm
  let := p.preirreducible a hov
  let := local_of_cover a.charts a.cover
  let : ∀ i, Algebra.FiniteType K (T i) := p.finite
  have sep := p.separated a hov
  obtain ⟨_,hu,all⟩ := h
  obtain ⟨c,_⟩ := coordinates_of_immersion a F hf hs hu
  let := (c.scalar hu).toRingHom.toAlgebra
  let := c.tower hu
  let := c.fraction a hu
  obtain ⟨α,_,_,_,extra,_⟩ := all E Y ι P T a O w c sep f hp hm
  obtain ⟨_,_,g⟩ := extra
  exact p.conclude a sep (g (Coordinates.compact a))

end ProjBridge
end
