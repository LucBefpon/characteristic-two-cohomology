import PhaseTwo.GroundFiltrationDegree
import PhaseTwo.GroundFiltrationRestricted

/-! # Degreewise filtrations of the restricted source on the relative twist -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField HeightKernel UpperField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
variable [IsAlgClosed L] {F : (H.extendField L).Flag} (d : F.Data)
    {σ : (splitTorus K F.rank).Hom H.frobeniusTwist}
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K))) (hs : Matches F σ)
include hι hs


theorem ext_source (q : ℕ) :
    Refined d ((derived red.smooth).alongHom ι.frobeniusTwist).rep (G.FirstExtq q)
      (extPart redH ι q)
      (sourceCount (ι.scalarExtension L) (red.extendField L) d q) := by
  have u := levi_geometric redH red hι L
  exact cut_descent (along (extGeo red L) redH ι) redH hs (G.extAction.alongHom ι)
    (along_scalar (G.scalarExt_extends L) (G.scalarExt_coaction L) ι)
    (along_ordinary (extGeo red L) redH ι)
    (ext_restricted (redH.extendField L) (ι.scalarExtension L) (red.extendField L) d u q)
    (ext_piece_base (G := G) L q)


theorem bar_source (q : ℕ) :
    Refined d ((bar red.smooth).alongHom ι.frobeniusTwist).rep (G.Hq q)
      (barPart redH ι q)
      (sourceCount (ι.scalarExtension L) (red.extendField L) d q) := by
  have u := levi_geometric redH red hι L
  exact cut_descent (along (barGeo red L) redH ι) redH hs (G.cupAction.alongHom ι)
    (along_scalar (G.scalarBarH_extends L) (G.scalarBarH_coaction L) ι)
    (along_ordinary (barGeo red L) redH ι)
    (bar_restricted (redH.extendField L) (ι.scalarExtension L) (red.extendField L) d u q)
    (bar_piece_base (G := G) L q)


theorem tate_source (q : ℕ) :
    Refined d ((tate red.smooth).alongHom ι.frobeniusTwist).rep (ABReview.tatePiece red q)
      (tatePart redH ι red q)
      (sourceCount (ι.scalarExtension L) (red.extendField L) d q) := by
  have u := levi_geometric redH red hι L
  exact cut_descent (along (tateGeo red L) redH ι) redH hs (G.tateAction.alongHom ι)
    (along_scalar (G.scalarT_extends L) (G.scalarT_coaction L) ι)
    (along_ordinary (tateGeo red L) redH ι)
    (tate_restricted (redH.extendField L) (ι.scalarExtension L) (red.extendField L) d u q)
    (tate_piece_base red L q)

end
end PhaseTwo.GroundFiltration
