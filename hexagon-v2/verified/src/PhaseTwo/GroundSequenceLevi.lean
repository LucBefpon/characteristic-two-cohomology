import PhaseTwo.GroundSequenceExact
import PhaseTwo.GroundFiltrationSource
import PhaseTwo.HeightKernelForms

/-! # Equivariant sections over K of the restriction on every degree and height quotient -/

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
include hι hs d


theorem ext_split (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((derived red.smooth).alongHom ι.frobeniusTwist).rep
      (derived redH.smooth).rep
      (extPart_strict redH ι red hι q (m-1)) (extPart_strict redH ι red hι q m)) := by
  have u := levi_geometric redH red hι L
  have hf : ((derived red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (derived redH.smooth).rep ι.pullExt.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (derived_over ι redH.smooth red.smooth) v x
  exact split_cut (along (extGeo red L) redH ι) redH hs (G.extAction.alongHom ι)
    (along_scalar (G.scalarExt_extends L) (G.scalarExt_coaction L) ι)
    (along_ordinary (extGeo red L) redH ι)
    (ext_restricted (redH.extendField L) (ι.scalarExtension L) (red.extendField L) d u q)
    (ext_kernel_finiteGood (redH.extendField L) (ι.scalarExtension L) (red.extendField L) u d q)
    (ext_piece_base (G := G) L q) (extKernel_base ι L q) hf m
    (extPart_strict redH ι red hι q (m-1)) (extPart_strict redH ι red hι q m)

theorem bar_split (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((bar red.smooth).alongHom ι.frobeniusTwist).rep
      (bar redH.smooth).rep
      (barPart_strict redH ι red hι q (m-1)) (barPart_strict redH ι red hι q m)) := by
  have u := levi_geometric redH red hι L
  have hf : ((bar red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (bar redH.smooth).rep ι.pullH.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (bar_over ι redH.smooth red.smooth) v x
  exact split_cut (along (barGeo red L) redH ι) redH hs (G.cupAction.alongHom ι)
    (along_scalar (G.scalarBarH_extends L) (G.scalarBarH_coaction L) ι)
    (along_ordinary (barGeo red L) redH ι)
    (bar_restricted (redH.extendField L) (ι.scalarExtension L) (red.extendField L) d u q)
    (bar_kernel_finiteGood (redH.extendField L) (ι.scalarExtension L) (red.extendField L) u d q)
    (bar_piece_base (G := G) L q) (barKernel_base ι L q) hf m
    (barPart_strict redH ι red hι q (m-1)) (barPart_strict redH ι red hι q m)

theorem tate_split (q : ℕ) (m : ℤ) :
    Nonempty (SplitLayers ((tate red.smooth).alongHom ι.frobeniusTwist).rep
      (tate redH.smooth).rep
      (tatePart_strict redH ι red hι q (m-1)) (tatePart_strict redH ι red hι q m)) := by
  have u := levi_geometric redH red hι L
  have hf : ((tate red.smooth).alongHom ι.frobeniusTwist).rep.Intertwines
      (tate redH.smooth).rep ι.pullT.toLinearMap := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro v x
    rw [AlgebraAction.alongHom_action]
    exact AlgebraAction.over_action.mp (tate_over ι redH.smooth red.smooth) v x
  exact split_cut (along (tateGeo red L) redH ι) redH hs (G.tateAction.alongHom ι)
    (along_scalar (G.scalarT_extends L) (G.scalarT_coaction L) ι)
    (along_ordinary (tateGeo red L) redH ι)
    (tate_restricted (redH.extendField L) (ι.scalarExtension L) (red.extendField L) d u q)
    (tate_kernel_finiteGood (redH.extendField L) (ι.scalarExtension L) (red.extendField L) u d q)
    (tate_piece_base red L q) (tateKernel_base ι red L q) hf m
    (tatePart_strict redH ι red hι q (m-1)) (tatePart_strict redH ι red hι q m)

end
end PhaseTwo.GroundSequence
