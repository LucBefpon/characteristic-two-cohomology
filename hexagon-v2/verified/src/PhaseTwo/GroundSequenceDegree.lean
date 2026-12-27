import PhaseTwo.GroundSequenceNegative
import PhaseTwo.GroundSequenceHeight
import PhaseTwo.GroundFiltrationSource
import PhaseTwo.GroundFiltrationLevi
import PhaseTwo.HeightKernelForms

/-! # Compatible strict filtrations for all Levi restrictions in each degree -/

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


theorem ext_joint (q : ℕ) :
    Joint d ((derived red.smooth).alongHom ι.frobeniusTwist).rep (derived redH.smooth).rep
      ι.pullExt.toLinearMap (G.FirstExtq q) (extPart redH ι q) := by
  have hf : ((derived red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (derived redH.smooth).rep ι.pullExt.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (derived_over ι redH.smooth red.smooth) v x
  refine joint hf (GroundFiltration.ext_source redH ι red d hι hs q)
    (GroundFiltration.ext_kernel redH ι red d hι hs q)
    (GroundFiltration.ext_degree redH d hs q)
    (extPart_strict redH ι red hι q) ?_ ?_ ?_
  · rw [extPart,half_negative (along (extGeo red L) redH ι) redH d (G.extAction.alongHom ι)
      (along_scalar (G.scalarExt_extends L) (G.scalarExt_coaction L) ι),inf_bot_eq]
  · exact fun _ _ h => inf_le_inf_left _ ((half (height redH (G.extAction.alongHom ι))).mono h)
  intro x hx
  obtain ⟨m,hm⟩ := (half (height redH (G.extAction.alongHom ι))).exhaustive x
  exact ⟨m,hx,hm⟩

theorem bar_joint (q : ℕ) :
    Joint d ((bar red.smooth).alongHom ι.frobeniusTwist).rep (bar redH.smooth).rep
      ι.pullH.toLinearMap (G.Hq q) (barPart redH ι q) := by
  have hf : ((bar red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (bar redH.smooth).rep ι.pullH.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (bar_over ι redH.smooth red.smooth) v x
  refine joint hf (GroundFiltration.bar_source redH ι red d hι hs q)
    (GroundFiltration.bar_kernel redH ι red d hι hs q)
    (GroundFiltration.bar_degree redH d hs q)
    (barPart_strict redH ι red hι q) ?_ ?_ ?_
  · rw [barPart,half_negative (along (barGeo red L) redH ι) redH d (G.cupAction.alongHom ι)
      (along_scalar (G.scalarBarH_extends L) (G.scalarBarH_coaction L) ι),inf_bot_eq]
  · exact fun _ _ h => inf_le_inf_left _ ((half (height redH (G.cupAction.alongHom ι))).mono h)
  intro x hx
  obtain ⟨m,hm⟩ := (half (height redH (G.cupAction.alongHom ι))).exhaustive x
  exact ⟨m,hx,hm⟩

theorem tate_joint (q : ℕ) :
    Joint d ((tate red.smooth).alongHom ι.frobeniusTwist).rep (tate redH.smooth).rep
      ι.pullT.toLinearMap (ABReview.tatePiece red q) (tatePart redH ι red q) := by
  have hf : ((tate red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (tate redH.smooth).rep ι.pullT.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (tate_over ι redH.smooth red.smooth) v x
  refine joint hf (GroundFiltration.tate_source redH ι red d hι hs q)
    (GroundFiltration.tate_kernel redH ι red d hι hs q)
    (GroundFiltration.tate_degree redH d hs q)
    (tatePart_strict redH ι red hι q) ?_ ?_ ?_
  · rw [tatePart,half_negative (along (tateGeo red L) redH ι) redH d (G.tateAction.alongHom ι)
      (along_scalar (G.scalarT_extends L) (G.scalarT_coaction L) ι),inf_bot_eq]
  · exact fun _ _ h => inf_le_inf_left _ ((half (height redH (G.tateAction.alongHom ι))).mono h)
  intro x hx
  obtain ⟨m,hm⟩ := (half (height redH (G.tateAction.alongHom ι))).exhaustive x
  exact ⟨m,hx,hm⟩

end
end PhaseTwo.GroundSequence
