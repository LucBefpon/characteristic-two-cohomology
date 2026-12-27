import PhaseTwo.BSplit
import PhaseTwo.GroundCharacterKernels
import PhaseTwo.GroundSequenceLevi

/-!
# Theorem B on Levi restriction over a split field

The acting group on both sides is the relative twist of the Levi.
The degree and height layers form split exact sequences of representations.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open GroundFiltration HeightField FrobeniusAction UpperField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi (IsLevi)
open HeightKernel GroundSequence GroundCharacter
variable {K A B L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {ι : H.Hom G}
    (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
variable {F : (H.extendField L).Flag} {σ : (splitTorus K F.rank).Hom H.frobeniusTwist}
    (d : F.Data)

structure LeviWeights (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (d : F.Data)
    (σ : (splitTorus K F.rank).Hom H.frobeniusTwist) : Prop where
  target : SplitWeights redH d σ
  extSource : Through d ((derived red.smooth).alongHom ι.frobeniusTwist).rep ⊤ G.FirstExtq
  extGood : Through d ((derived red.smooth).alongHom ι.frobeniusTwist).rep
    (LinearMap.ker ι.pullExt.toLinearMap) (extKernel ι)
  extPieces : ∀ q, Refined d ((derived red.smooth).alongHom ι.frobeniusTwist).rep
    (extKernel ι q) (extJoint redH ι q)
    (kernelCount (ι.scalarExtension L) (red.extendField L) d q)
  extExact : ∀ q m, Nonempty (SplitLayers ((derived red.smooth).alongHom ι.frobeniusTwist).rep
    (derived redH.smooth).rep
    (extPart_strict redH ι red hι q (m-1)) (extPart_strict redH ι red hι q m))
  extSeries : Formal.sum (extChar red (ι.frobeniusTwist.comp σ)) id Formal.locallyFinite_id =
    Formal.sum (extKernelChar red σ ι) id Formal.locallyFinite_id + sectionSeries redH d σ
  barSource : Through d ((bar red.smooth).alongHom ι.frobeniusTwist).rep ⊤ G.Hq
  barGood : Through d ((bar red.smooth).alongHom ι.frobeniusTwist).rep
    (LinearMap.ker ι.pullH.toLinearMap) (barKernel ι)
  barPieces : ∀ q, Refined d ((bar red.smooth).alongHom ι.frobeniusTwist).rep
    (barKernel ι q) (barJoint redH ι q)
    (kernelCount (ι.scalarExtension L) (red.extendField L) d q)
  barExact : ∀ q m, Nonempty (SplitLayers ((bar red.smooth).alongHom ι.frobeniusTwist).rep
    (bar redH.smooth).rep
    (barPart_strict redH ι red hι q (m-1)) (barPart_strict redH ι red hι q m))
  barSeries : Formal.sum (barChar red (ι.frobeniusTwist.comp σ)) id Formal.locallyFinite_id =
    Formal.sum (barKernelChar red σ ι) id Formal.locallyFinite_id + sectionSeries redH d σ
  tateSource : Through d ((tate red.smooth).alongHom ι.frobeniusTwist).rep ⊤ (ABReview.tatePiece red)
  tateGood : Through d ((tate red.smooth).alongHom ι.frobeniusTwist).rep
    (LinearMap.ker ι.pullT.toLinearMap) (tateKernel ι red)
  tatePieces : ∀ q, Refined d ((tate red.smooth).alongHom ι.frobeniusTwist).rep
    (tateKernel ι red q) (tateJoint redH ι red q)
    (kernelCount (ι.scalarExtension L) (red.extendField L) d q)
  tateExact : ∀ q m, Nonempty (SplitLayers ((tate red.smooth).alongHom ι.frobeniusTwist).rep
    (tate redH.smooth).rep
    (tatePart_strict redH ι red hι q (m-1)) (tatePart_strict redH ι red hι q m))
  tateSeries : Formal.sum (tateChar red (ι.frobeniusTwist.comp σ)) id Formal.locallyFinite_id =
    Formal.sum (tateKernelChar red σ ι) id Formal.locallyFinite_id + sectionSeries redH d σ

theorem theoremB_levi_split (hs : Matches F σ) : LeviWeights redH red hι d σ where
  target := theoremB_split redH d hs
  extSource := ext_source_good redH ι red d hι hs
  extGood := ext_kernel_good redH ι red d hι hs
  extPieces := ext_kernel redH ι red d hι hs
  extExact := GroundSequence.ext_split redH ι red d hι hs
  extSeries := restriction_series redH red hι d hs
  barSource := bar_source_good redH ι red d hι hs
  barGood := bar_kernel_good redH ι red d hι hs
  barPieces := bar_kernel redH ι red d hι hs
  barExact := GroundSequence.bar_split redH ι red d hι hs
  barSeries := bar_restriction redH red hι d hs
  tateSource := tate_source_good redH ι red d hι hs
  tateGood := tate_kernel_good redH ι red d hι hs
  tatePieces := tate_kernel redH ι red d hι hs
  tateExact := GroundSequence.tate_split redH ι red d hι hs
  tateSeries := tate_restriction redH red hι d hs

end
end PhaseTwo
