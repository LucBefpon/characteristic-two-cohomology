import PhaseTwo.IsotypicExt
import PhaseTwo.IsotypicBar
import PhaseTwo.IsotypicTate
import PhaseTwo.IsotypicRank
import PhaseTwo.IsotypicOrbitTest

/-! # All source and kernel filtrations over the original field in one chart -/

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

/-- One splitting field and one set of coordinates for the three realizations
of cohomology and for all three actual restriction kernels. -/
structure LeviFiltrations (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (d : F.Data) : Prop where
  extSource :
    Filtered redH d (G.scalarExt_extends E)
      ((derived red.smooth).alongHom ι.frobeniusTwist)
      ((derived (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      ⊤ G.FirstExtq
      (extPart redH ι)
      (extPart (redH.extendField E) (ι.scalarExtension E))
      (sourceCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d)
  extKernel :
    Filtered redH d (G.scalarExt_extends E)
      ((derived red.smooth).alongHom ι.frobeniusTwist)
      ((derived (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      (LinearMap.ker ι.pullExt.toLinearMap) (extKernel ι)
      (extJoint redH ι)
      (extJoint (redH.extendField E) (ι.scalarExtension E))
      (kernelCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d)
  barSource :
    Filtered redH d (G.scalarBarH_extends E)
      ((bar red.smooth).alongHom ι.frobeniusTwist)
      ((bar (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      ⊤ G.Hq
      (barPart redH ι)
      (barPart (redH.extendField E) (ι.scalarExtension E))
      (sourceCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d)
  barKernel :
    Filtered redH d (G.scalarBarH_extends E)
      ((bar red.smooth).alongHom ι.frobeniusTwist)
      ((bar (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      (LinearMap.ker ι.pullH.toLinearMap) (barKernel ι)
      (barJoint redH ι)
      (barJoint (redH.extendField E) (ι.scalarExtension E))
      (kernelCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d)
  tateSource :
    Filtered redH d (G.scalarT_extends E)
      ((tate red.smooth).alongHom ι.frobeniusTwist)
      ((tate (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      ⊤ (ABReview.tatePiece red)
      (tatePart redH ι red)
      (tatePart (redH.extendField E) (ι.scalarExtension E) (red.extendField E))
      (sourceCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d)
  tateKernel :
    Filtered redH d (G.scalarT_extends E)
      ((tate red.smooth).alongHom ι.frobeniusTwist)
      ((tate (red.extendField E).smooth).alongHom (ι.scalarExtension E).frobeniusTwist)
      (LinearMap.ker ι.pullT.toLinearMap) (tateKernel ι red)
      (tateJoint redH ι red)
      (tateJoint (redH.extendField E) (ι.scalarExtension E) (red.extendField E))
      (kernelCount ((ι.scalarExtension E).scalarExtension L)
        ((red.extendField E).extendField L) d)

include hι hs in
theorem levi_filtrations : LeviFiltrations redH ι red d :=
  ⟨Isotypic.ext_source redH ι red hι d hs,
    Isotypic.ext_kernel redH ι red hι d hs,
    Isotypic.bar_source redH ι red hι d hs,
    Isotypic.bar_kernel redH ι red hι d hs,
    Isotypic.tate_source redH ι red hι d hs,
    Isotypic.tate_kernel redH ι red hι d hs⟩

end
end PhaseTwo.Isotypic
