import PhaseTwo.IsotypicFiltered
import PhaseTwo.GroundFiltrationLevi
import PhaseTwo.GroundFiltrationSource

/-! # Nonsplit Levi filtrations on Ext and the actual restriction kernel -/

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

theorem ext_source :
    Filtered redH d (G.scalarExt_extends E)
      ((derived red.smooth).alongHom ι.frobeniusTwist)
      ((derived (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      ⊤ G.FirstExtq
      (extPart redH ι)
      (extPart (redH.extendField E) (ι.scalarExtension E))
      (sourceCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d) :=
  filtered redH (G.scalarExt_extends E)
    (changed_along redH ι (G.scalarExt_extends E) (derived_factor (G := G) red.smooth)
      (derived_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarExt_coaction E))
    hs (extBasis redH ι red) (GaloisLayer.ext_stable redH ι red)
    (extPart_scalar redH ι E)
    (GroundFiltration.ext_source (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs)

theorem ext_kernel :
    Filtered redH d (G.scalarExt_extends E)
      ((derived red.smooth).alongHom ι.frobeniusTwist)
      ((derived (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      (LinearMap.ker ι.pullExt.toLinearMap) (extKernel ι)
      (extJoint redH ι)
      (extJoint (redH.extendField E) (ι.scalarExtension E))
      (kernelCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d) :=
  filtered redH (G.scalarExt_extends E)
    (changed_along redH ι (G.scalarExt_extends E) (derived_factor (G := G) red.smooth)
      (derived_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarExt_coaction E))
    hs (extKernelBasis redH ι red) (GaloisLayer.ext_kernel_stable redH ι red)
    (extJoint_scalar redH ι E)
    (GroundFiltration.ext_kernel (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs)
end
end PhaseTwo.Isotypic
