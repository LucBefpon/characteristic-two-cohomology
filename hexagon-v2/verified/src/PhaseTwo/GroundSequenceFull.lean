import PhaseTwo.GroundSequenceGlobal
import PhaseTwo.GroundSequenceDegree
import PhaseTwo.GroundFiltrationCohomology

/-! # Common strict filtrations for the entire algebra, restriction kernel and image -/

namespace PhaseTwo.GroundSequence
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
open GroundFiltration
include hι hs redH


theorem ext_full :
    Full d ((derived red.smooth).alongHom ι.frobeniusTwist).rep (derived redH.smooth).rep
      ι.pullExt.toLinearMap ⊤ G.FirstExtq (extPart redH ι) := by
  refine merge (extSum G) (extSum H) ?_ (ext_joint redH ι red d hι hs)
  rintro n _ ⟨x,hx,rfl⟩
  obtain ⟨m,hm⟩ := (half (height redH (G.extAction.alongHom ι))).exhaustive x
  exact ((extPart_strict redH ι red hι n m).le ⟨x,⟨hx,hm⟩,rfl⟩).1

theorem bar_full :
    Full d ((bar red.smooth).alongHom ι.frobeniusTwist).rep (bar redH.smooth).rep
      ι.pullH.toLinearMap ⊤ G.Hq (barPart redH ι) := by
  refine merge (barSum G) (barSum H) ?_ (bar_joint redH ι red d hι hs)
  rintro n _ ⟨x,hx,rfl⟩
  obtain ⟨m,hm⟩ := (half (height redH (G.cupAction.alongHom ι))).exhaustive x
  exact ((barPart_strict redH ι red hι n m).le ⟨x,⟨hx,hm⟩,rfl⟩).1

theorem tate_full :
    Full d ((tate red.smooth).alongHom ι.frobeniusTwist).rep (tate redH.smooth).rep
      ι.pullT.toLinearMap ⊤ (ABReview.tatePiece red) (tatePart redH ι red) := by
  refine merge (tateSum red) (tateSum redH) ?_ (tate_joint redH ι red d hι hs)
  rintro n _ ⟨x,hx,rfl⟩
  obtain ⟨m,hm⟩ := (half (height redH (G.tateAction.alongHom ι))).exhaustive x
  exact ((tatePart_strict redH ι red hι n m).le ⟨x,⟨hx,hm⟩,rfl⟩).1

end
end PhaseTwo.GroundSequence
