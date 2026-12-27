import PhaseTwo.IsotypicFiltered
import PhaseTwo.GroundFiltrationLevi
import PhaseTwo.GroundFiltrationSource

/-! # Nonsplit Levi filtrations on bar cohomology and the actual restriction kernel -/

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

theorem bar_source :
    Filtered redH d (G.scalarBarH_extends E)
      ((bar red.smooth).alongHom ι.frobeniusTwist)
      ((bar (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      ⊤ G.Hq
      (barPart redH ι)
      (barPart (redH.extendField E) (ι.scalarExtension E))
      (sourceCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d) :=
  filtered redH (G.scalarBarH_extends E)
    (changed_along redH ι (G.scalarBarH_extends E) (bar_factor (G := G) red.smooth)
      (bar_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarBarH_coaction E))
    hs (barBasis redH ι red) (GaloisLayer.bar_stable redH ι red)
    (barPart_scalar redH ι E)
    (GroundFiltration.bar_source (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs)

theorem bar_kernel :
    Filtered redH d (G.scalarBarH_extends E)
      ((bar red.smooth).alongHom ι.frobeniusTwist)
      ((bar (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      (LinearMap.ker ι.pullH.toLinearMap) (barKernel ι)
      (barJoint redH ι)
      (barJoint (redH.extendField E) (ι.scalarExtension E))
      (kernelCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d) :=
  filtered redH (G.scalarBarH_extends E)
    (changed_along redH ι (G.scalarBarH_extends E) (bar_factor (G := G) red.smooth)
      (bar_factor (G := G.extendField E) (red.extendField E).smooth) (G.scalarBarH_coaction E))
    hs (barKernelBasis redH ι red) (GaloisLayer.bar_kernel_stable redH ι red)
    (barJoint_scalar redH ι E)
    (GroundFiltration.bar_kernel (redH.extendField E) (ι.scalarExtension E) (red.extendField E)
      d (levi_tower redH red hι E) hs)
end
end PhaseTwo.Isotypic
