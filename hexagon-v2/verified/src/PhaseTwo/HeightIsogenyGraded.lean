import PhaseTwo.HeightIsogenyImage

/-! # The two filtrations, actions and images of each cohomological pullback -/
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
open FrobeniusAction CohomologyHeight
include hπ

theorem pullExt : (CohomologyHeight.H redG).Preserves
    (CohomologyHeight.H redH) π.pullExt :=
  half_preserves (HeightIsogeny.preserves redH redG hπ π.ext_over)

theorem image_Ext :
    Image π (extActions redG) (extActions redH) (pullExt redH redG hπ) :=
  image redH hπ _ _ _ π.ext_over (derived_over π redH.smooth redG.smooth)
    (injective_Ext redH redG hπ) (fun m x => (reflect_Ext redH redG hπ (2*m) x).mp)
    (range_Ext redH redG hπ)

theorem pullT : (CohomologyHeight.T redG).Preserves
    (CohomologyHeight.T redH) π.pullT :=
  half_preserves (HeightIsogeny.preserves redH redG hπ π.tate_over)

theorem image_T :
    Image π (tateActions redG) (tateActions redH) (pullT redH redG hπ) :=
  image redH hπ _ _ _ π.tate_over (tate_over π redH.smooth redG.smooth)
    (injective_T redH redG hπ) (fun m x => (reflect_T redH redG hπ (2*m) x).mp)
    (range_T redH redG hπ)

theorem pullH : (CohomologyHeight.BarH redG).Preserves
    (CohomologyHeight.BarH redH) π.pullH :=
  half_preserves (HeightIsogeny.preserves redH redG hπ π.cup_over)

theorem image_H :
    Image π (barActions redG) (barActions redH) (pullH redH redG hπ) :=
  image redH hπ _ _ _ π.cup_over (bar_over π redH.smooth redG.smooth)
    (injective_H redH redG hπ) (fun m x => (reflect_H redH redG hπ (2*m) x).mp)
    (range_H redH redG hπ)

end
end PhaseTwo.HeightIsogeny
