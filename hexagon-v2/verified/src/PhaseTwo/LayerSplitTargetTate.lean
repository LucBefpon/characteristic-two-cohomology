import PhaseTwo.IsotypicFiltered
import PhaseTwo.GroundFiltrationDegree
import PhaseTwo.FrobeniusActionExtension

/-! # Orbit filtration of the Tate target with its multiplicities -/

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
theorem tate_target_scalar (q : ℕ) (m : ℤ) :
    extendSpace (H.scalarT_extends E) (GaloisFiltration.level (CohomologyHeight.T red) (ABReview.tatePiece red) q m) =
      GaloisFiltration.level (CohomologyHeight.T (red.extendField E)) (ABReview.tatePiece (red.extendField E)) q m := by
  rw [GaloisFiltration.level,GaloisFiltration.level,CohomologyHeight.T,CohomologyHeight.T,
    extend_inter,half_space,half_space,
    height_scalar (H.scalarT_extends E) (H.scalarT_coaction E) red]
  exact congrArg (fun M => M ⊓ _) (extend_tatePiece red E q)

include hs in
theorem tate_target :
    Filtered red d (H.scalarT_extends E)
      (tate red.smooth) (tate (red.extendField E).smooth) ⊤ (ABReview.tatePiece red)
      (GaloisFiltration.level (CohomologyHeight.T red) (ABReview.tatePiece red))
      (GaloisFiltration.level (CohomologyHeight.T (red.extendField E)) (ABReview.tatePiece (red.extendField E))) (targetCount d) := by
  let b := GaloisFiltration.tateBasis red
  exact filtered red (H.scalarT_extends E) (tate_change E (G := H) red.smooth) hs
    (sourceBasis (CohomologyHeight.T red) b.sum b.finite b.negative) b.level_stable
    (tate_target_scalar red) (tate_degree (red.extendField E) d hs)
end
end PhaseTwo.LayerSplit
