import PhaseTwo.EtaleNeighborhoodImage
import PhaseTwo.Etale

/-! # Faithfully flat, finitely presented étale covers of a principal open -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Multiplicity PhaseTwo.Etale PhaseTwo.Chart
open CharTwo.ExtensionA204.IntegrationDischarge
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}


variable [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]

theorem flat (h : Certificate f) : letI := f.toRingHom.toAlgebra; Flat R S := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  change Flat R S
  exact jet_flat (K := K) (R := R) (S := S) h.jet

theorem fppf (h : Certificate f)
    (hl : ∀ x : R →ₐ[K] K, ∃ y : S →ₐ[K] K, y.comp f = x) : Fppf f.toRingHom := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  exact ⟨⟨flat h,pure_of_points (K := K) (flat h) hl⟩,h.presentation⟩

/-- A chart is a faithfully flat étale cover on restricting to a principal
neighbourhood of any marked image point. The source is the full preimage. -/
theorem cover (h : Certificate f) (u : S →ₐ[K] K) :
    ∃ (a : R) (g : Localization.Away a →ₐ[K] Localization.Away (f a)),
      u (f a) ≠ 0 ∧ g.comp (loc K a) = (loc K (f a)).comp f ∧
      Certificate g ∧ Fppf g.toRingHom := by
  obtain ⟨a,ha,hl⟩ := open_image (h.jet u)
  let := loc_type K a
  let := loc_type K (f a)
  let φ := (loc K (f a)).comp f
  have hu : IsUnit (φ a) := loc_unit K (f a)
  let g := awayLiftAlgHom φ hu
  have he : g.comp (loc K a) = φ := loc_eval hu
  have hg : Certificate g := by
    apply Lifts.certificate
    refine Lifts.ascend (g := g) ?_ (lifts_loc K a)
    rw [he]
    exact Lifts.comp (lifts_loc K (f a)) h.lifts
  refine ⟨a,g,ha,he,hg,fppf hg ?_⟩
  intro x
  obtain ⟨y,hy⟩ := hl (x.comp (loc K a)) ((loc_unit K a).map x).ne_zero
  have huv : IsUnit (y (f a)) := by
    change IsUnit ((y.comp f) a)
    rw [hy]
    exact (loc_unit K a).map x
  refine ⟨awayLiftAlgHom y huv,loc_ext ?_⟩
  rw [AlgHom.comp_assoc,he,← hy]
  unfold φ
  rw [← AlgHom.comp_assoc,loc_eval]


end
end PhaseTwo.EtaleNeighborhood
