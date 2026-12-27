import PhaseTwo.IsotypicFiltered
import PhaseTwo.GroundFiltrationDegree
import PhaseTwo.FrobeniusActionExtension

/-! # Orbit filtration of the Bar target with its multiplicities -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction GroundFiltration GaloisLayer UpperField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {H : AffineGroup K A} (red : H.Reductive)
    {E L : Type} [Field E] [Algebra K E] [CharP E 2] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : Matches F σ)

omit [FiniteDimensional K E] [IsGalois K E] in
theorem bar_target_scalar (q : ℕ) (m : ℤ) :
    extendSpace (H.scalarBarH_extends E) (GaloisFiltration.level (CohomologyHeight.BarH red) H.Hq q m) =
      GaloisFiltration.level (CohomologyHeight.BarH (red.extendField E)) (H.extendField E).Hq q m := by
  rw [GaloisFiltration.level,GaloisFiltration.level,CohomologyHeight.BarH,CohomologyHeight.BarH,
    extend_inter,half_space,half_space,
    height_scalar (H.scalarBarH_extends E) (H.scalarBarH_coaction E) red]
  exact congrArg (fun M => M ⊓ _) (H.extendBarH_degree E q)

include hs in
theorem bar_target :
    Filtered red d (H.scalarBarH_extends E)
      (bar red.smooth) (bar (red.extendField E).smooth) ⊤ H.Hq
      (GaloisFiltration.level (CohomologyHeight.BarH red) H.Hq)
      (GaloisFiltration.level (CohomologyHeight.BarH (red.extendField E)) (H.extendField E).Hq) (targetCount d) := by
  let b := GaloisFiltration.barBasis red
  exact filtered red (H.scalarBarH_extends E) (bar_change E (G := H) red.smooth) hs
    (sourceBasis (CohomologyHeight.BarH red) b.sum b.finite b.negative) b.level_stable
    (bar_target_scalar red) (bar_degree (red.extendField E) d hs)
end
end PhaseTwo.LayerSplit
