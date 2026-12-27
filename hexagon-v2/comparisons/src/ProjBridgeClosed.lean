import ProjBridgeQuotient
import ProjBridgeIdeal
import ProjBridgeModel
import ProjBridgeNormal

/-! Application with no given target sheaf or atlas. Start with a
homogeneous prime, construct the closed projective model including its
function field and therefore all the rings in the action test. -/
noncomputable section
namespace ProjBridge.ProjectiveIdeal
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
attribute [local instance] fraction

variable {K ι : Type} [Field K] [Nonempty ι] (J : ProjectiveIdeal K ι) (k : ι)

omit [Nonempty ι] in
theorem locus :
    (J.coordinates k).closedSet =
      {q : ProjectiveSpace ι K | J.point.asIdeal ≤ q.val.asIdeal} := by
  unfold Coordinates.closedSet
  rw [J.recover]

abbrev space := (J.coordinates k).Model

abbrev sheaf : GivenSheaf K (J.functionField k) (J.space k) := (J.coordinates k).structureSheaf

abbrev cover : (J.sheaf k).Cover (J.charts k) := (J.coordinates k).modelCover

theorem local_ring (q : J.space k) (z : J.functionField k) :
    z ∈ (J.sheaf k).stalks q ↔ (J.coordinates k).FractionAt 0 q z := by
  rw [sheaf,Coordinates.structure_stalks,Coordinates.model_mem]

variable {R A Q : Type} [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {red : G.Reductive}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} [Finite ι]
    [Field Q] [Algebra K Q] [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q]

/-- Apply the projective conclusion from the marked families to the
closed model. The only normality hypothesis concerns its local rings. -/
theorem apply_model (h : ProjectiveEmbeddings red X j)
    (hn : ∀ y, IsIntegrallyClosed ((J.sheaf k).stalks y))
    (F : RingedMap (J.sheaf k).stalks (openRings K Q (CharTwo.OrbitOpen.charts j)))
    (hf : Topology.IsOpenEmbedding F.pt) (hs : StalkIso F) :
    let O : Opens (J.space k) := ⟨Set.range F.pt,hf.isOpen_range⟩
    let w : O ≃ₜ zariski (CharTwo.OrbitOpen.charts j) := hf.isEmbedding.toHomeomorph.symm
    letI := productDomain red (J.functionField k)
    letI : ∀ i, IsDomain (J.charts k i ⊗[K] A) := fun i => Product.chartDomain (J.charts k i) A
    ∀ f : ∀ i, PrimeSpectrum (J.charts k i ⊗[K] A) → J.space k,
      (∀ i, (J.sheaf k).HasPullback (Product.source (J.charts k i) A) (f i)) →
      (∀ i, QuotAtlas.OnClosed X (J.cover k) w i (f i)) →
        ProjectiveConclusion (J.coordinates k) (J.cover k) := by
  let := (normal_iff (J.cover k)).mp hn
  exact h Q (J.functionField k) (J.space k) ι (J.sheaf k) (J.charts k)
    (J.coordinates k) (J.cover k) (J.coordinates k).model_overlaps F hf hs

end ProjBridge.ProjectiveIdeal
end
