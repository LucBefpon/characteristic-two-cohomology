import PhaseTwo.HeightIsogenyKernel
import PhaseTwo.HeightIsogenyPull

/-! # Images of central pullback over arbitrary fields, with the whole twisted kernel -/
namespace PhaseTwo.HeightIsogeny
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {H : AffineGroup K A} {G : AffineGroup K B}
  {π : H.Hom G}
variable (redH : H.Reductive) (redG : G.Reductive) (hπ : CentralIsogeny π)
open FrobeniusAction

include redG hπ

theorem range_Ext :
    π.pullExt.range = π.frobeniusTwist.kernelFixed (derived redH.smooth) := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  have he := p.pullExt_range_eq (redH.extendField L) (redG.extendField L)
    (derived_factor (G := H.extendField L) (redH.extendField L).smooth)
  exact range_of_scalar (H.scalarExt_extends L) redH.smooth redG.smooth
    (derived_change L redH.smooth) (G.scalarExt_extends L) (π.scalarExt_natural L)
    (π.frobeniusTwist.range_le_kernelFixed (derived_over π redH.smooth redG.smooth)) he

theorem range_T :
    π.pullT.range = π.frobeniusTwist.kernelFixed (tate redH.smooth) := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  have he := p.pullT_range_eq (redH.extendField L) (redG.extendField L)
    (tate_factor (G := H.extendField L) (redH.extendField L).smooth)
  exact range_of_scalar (H.scalarT_extends L) redH.smooth redG.smooth
    (tate_change L redH.smooth) (G.scalarT_extends L) (BarFunctor.pullT_scalar π L)
    (π.frobeniusTwist.range_le_kernelFixed (tate_over π redH.smooth redG.smooth)) he

theorem range_H :
    π.pullH.range = π.frobeniusTwist.kernelFixed (bar redH.smooth) := by
  let L := AlgebraicClosure K
  let p := Clauses.centralIsogeny_scalarExtension L hπ
  have he := p.pullH_range_eq (redH.extendField L) (redG.extendField L)
    (bar_factor (G := H.extendField L) (redH.extendField L).smooth)
  exact range_of_scalar (H.scalarBarH_extends L) redH.smooth redG.smooth
    (bar_change L redH.smooth) (G.scalarBarH_extends L) (π.scalarBarH_natural L)
    (π.frobeniusTwist.range_le_kernelFixed (bar_over π redH.smooth redG.smooth)) he

end
end PhaseTwo.HeightIsogeny
