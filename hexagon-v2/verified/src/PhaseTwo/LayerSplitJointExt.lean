import PhaseTwo.LayerSplitJoint
import PhaseTwo.LayerSplitExt
import PhaseTwo.LayerSplitTargetExt
import PhaseTwo.IsotypicExt

/-! # The orbit filtrations and the split sequences for Ext over any ground field -/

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

theorem ext_joint :
    Joint redH d ((derived red.smooth).alongHom ι.frobeniusTwist) (derived redH.smooth)
      G.FirstExtq (extKernel ι) H.FirstExtq
      (R := extPart redH ι) (T := GaloisFiltration.level (CohomologyHeight.H redH) H.FirstExtq)
      (extPart_strict redH ι red hι)
      (sourceCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (kernelCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (targetCount d) :=
  joint redH d (extPart_strict redH ι red hι)
    (Isotypic.ext_source redH ι red hι d hs) (Isotypic.ext_kernel redH ι red hι d hs)
    (ext_target redH d hs) (LayerSplit.ext_split redH ι red hι)
end
end PhaseTwo.LayerSplit
