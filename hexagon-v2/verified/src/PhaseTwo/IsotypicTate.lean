import PhaseTwo.IsotypicFiltered
import PhaseTwo.GroundFiltrationLevi
import PhaseTwo.GroundFiltrationSource

/-! # Nonsplit Levi filtrations on the Tate ring and the actual restriction kernel -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open CharTwo.AstraSprint.Levi
open HeightKernel HeightField FrobeniusAction GroundFiltration GaloisLayer UpperField
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {E L : Type} [Field E] [Algebra K E] [CharP E 2] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : Matches F σ)
include hι hs

theorem tate_source :
    Filtered redH d (G.scalarT_extends E)
      ((tate red.smooth).alongHom ι.frobeniusTwist)
      ((tate (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      ⊤ (ABReview.tatePiece red)
      (tatePart redH ι red)
      (tatePart (redH.extendField E) (ι.scalarExtension E) (red.extendField E))
      (sourceCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d) :=
  filtered redH (G.scalarT_extends E)
    (changed_along redH ι (G.scalarT_extends E) (tate_factor (G := G) red.smooth)
      (tate_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarT_coaction E))
    hs (tateBasis redH ι red) (GaloisLayer.tate_stable redH ι red)
    (tatePart_scalar redH ι E red)
    (GroundFiltration.tate_source (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs)

theorem tate_kernel :
    Filtered redH d (G.scalarT_extends E)
      ((tate red.smooth).alongHom ι.frobeniusTwist)
      ((tate (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      (LinearMap.ker ι.pullT.toLinearMap) (tateKernel ι red)
      (tateJoint redH ι red)
      (tateJoint (redH.extendField E) (ι.scalarExtension E) (red.extendField E))
      (kernelCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d) :=
  filtered redH (G.scalarT_extends E)
    (changed_along redH ι (G.scalarT_extends E) (tate_factor (G := G) red.smooth)
      (tate_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarT_coaction E))
    hs (tateKernelBasis redH ι red hι) (GaloisLayer.tate_kernel_stable redH ι red)
    (tateJoint_scalar redH ι E red)
    (GroundFiltration.tate_kernel (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs)
end
end PhaseTwo.Isotypic
