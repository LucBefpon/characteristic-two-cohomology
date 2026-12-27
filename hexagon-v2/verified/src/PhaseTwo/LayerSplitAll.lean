import PhaseTwo.LayerSplitJointExt
import PhaseTwo.LayerSplitJointBar
import PhaseTwo.LayerSplitJointTate
import PhaseTwo.LayerSplitExact

/-! # Three joint filtrations and their equivariantly split restriction quotients -/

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

def Complete (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (d : F.Data) : Prop :=
    Joint redH d ((derived red.smooth).alongHom ι.frobeniusTwist) (derived redH.smooth)
      G.FirstExtq (extKernel ι) H.FirstExtq
      (R := extPart redH ι) (T := GaloisFiltration.level (CohomologyHeight.H redH) H.FirstExtq)
      (extPart_strict redH ι red hι)
      (sourceCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (kernelCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (targetCount d) ∧
    Joint redH d ((bar red.smooth).alongHom ι.frobeniusTwist) (bar redH.smooth)
      G.Hq (barKernel ι) H.Hq
      (R := barPart redH ι) (T := GaloisFiltration.level (CohomologyHeight.BarH redH) H.Hq)
      (barPart_strict redH ι red hι)
      (sourceCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (kernelCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (targetCount d) ∧
    Joint redH d ((tate red.smooth).alongHom ι.frobeniusTwist) (tate redH.smooth)
      (ABReview.tatePiece red) (tateKernel ι red) (ABReview.tatePiece redH)
      (R := tatePart redH ι red) (T := GaloisFiltration.level (CohomologyHeight.T redH) (ABReview.tatePiece redH))
      (tatePart_strict redH ι red hι)
      (sourceCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (kernelCount ((ι.scalarExtension E).scalarExtension L) ((red.extendField E).extendField L) d)
      (targetCount d)

include hs in
theorem complete : Complete redH ι red hι d :=
  ⟨LayerSplit.ext_joint redH ι red hι d hs,LayerSplit.bar_joint redH ι red hι d hs,
    LayerSplit.tate_joint redH ι red hι d hs⟩

end
end PhaseTwo.LayerSplit
