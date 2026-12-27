import PhaseTwo.LayerSplitJoint
import PhaseTwo.LayerSplitBar
import PhaseTwo.LayerSplitTargetBar
import PhaseTwo.IsotypicBar

/-! # The orbit filtrations and the split sequences for Bar over any ground field -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField GroundSequence Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open FrobeniusAction CharTwo.AstraSprint.Levi GroundFiltration
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    {E L : Type} [Field E] [Algebra K E] [CharP E 2] [FiniteDimensional K E] [IsGalois K E]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((H.extendField E).extendField L).Flag} (d : F.Data)
    {σ : (splitTorus E F.rank).Hom (H.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ)
include hs

theorem bar_joint :
    Joint redH d ((bar red.smooth).alongHom ι.frobeniusTwist) (bar redH.smooth)
      G.Hq (barKernel ι) H.Hq
      (R := barPart redH ι) (T := GaloisFiltration.level (CohomologyHeight.BarH redH) H.Hq)
      (barPart_strict redH ι red hι)
      (sourceCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (kernelCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (targetCount d) :=
  joint redH d (barPart_strict redH ι red hι)
    (Isotypic.bar_source redH ι red hι d hs) (Isotypic.bar_kernel redH ι red hι d hs)
    (bar_target redH d hs) (LayerSplit.bar_split redH ι red hι)
end
end PhaseTwo.LayerSplit
