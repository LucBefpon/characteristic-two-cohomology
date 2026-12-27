import PhaseTwo.IsotypicFiltered
import PhaseTwo.GroundFiltrationDegree
import PhaseTwo.FrobeniusActionExtension

/-! # Orbit filtration of the Ext target with its multiplicities -/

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
theorem ext_target_scalar (q : ℕ) (m : ℤ) :
    extendSpace (H.scalarExt_extends E) (GaloisFiltration.level (CohomologyHeight.H red) H.FirstExtq q m) =
      GaloisFiltration.level (CohomologyHeight.H (red.extendField E)) (H.extendField E).FirstExtq q m := by
  rw [GaloisFiltration.level,GaloisFiltration.level,CohomologyHeight.H,CohomologyHeight.H,
    extend_inter,half_space,half_space,
    height_scalar (H.scalarExt_extends E) (H.scalarExt_coaction E) red]
  exact congrArg (fun M => M ⊓ _) (H.extendExt_degree E q)

include hs in
theorem ext_target :
    Filtered red d (H.scalarExt_extends E)
      (derived red.smooth) (derived (red.extendField E).smooth) ⊤ H.FirstExtq
      (GaloisFiltration.level (CohomologyHeight.H red) H.FirstExtq)
      (GaloisFiltration.level (CohomologyHeight.H (red.extendField E)) (H.extendField E).FirstExtq) (targetCount d) := by
  let b := GaloisFiltration.extBasis red
  exact filtered red (H.scalarExt_extends E) (derived_change E (G := H) red.smooth) hs
    (sourceBasis (CohomologyHeight.H red) b.sum b.finite b.negative) b.level_stable
    (ext_target_scalar red) (ext_degree (red.extendField E) d hs)
end
end PhaseTwo.LayerSplit
