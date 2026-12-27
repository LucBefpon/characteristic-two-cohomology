import PhaseTwo.HeightSquare
import PhaseTwo.HeightIsogenyGraded
import PhaseTwo.HeightSplittingField

/-! # Naturality of the two height-graded comparisons

For a Levi these are the maps between the two intrinsic group filtrations.
The filtration with the Levi acting on both sides is a separate construction.
-/
namespace PhaseTwo.HeightNatural
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {D : AffineGroup K A} {G : AffineGroup K B}
  {π : D.Hom G}
open CharTwo.AstraSprint.Levi CohomologyHeight
variable (redD : D.Reductive) (redG : G.Reductive)

structure Commutes
    (hH : (H redG).Preserves (H redD) π.pullExt)
    (hT : (T redG).Preserves (T redD) π.pullT)
    (hB : (BarH redG).Preserves (BarH redD) π.pullH) : Prop where
  splitRees_over : ∀ z, hT.reesMap (splitRees redG z) = splitRees redD (hH.reesMap z)
  splitGr_over : ∀ z, hT.grMap (splitGr redG z) = splitGr redD (hH.grMap z)
  barRees_over : ∀ z, hH.reesMap (barRees redG z) = barRees redD (hB.reesMap z)
  barGr_over : ∀ z, hH.grMap (barGr redG z) = barGr redD (hB.grMap z)

theorem commutes (hH : (H redG).Preserves (H redD) π.pullExt)
    (hT : (T redG).Preserves (T redD) π.pullT)
    (hB : (BarH redG).Preserves (BarH redD) π.pullH)
    (he : ∀ x, π.pullT (splitting redG x) = splitting redD (π.pullExt x)) :
    Commutes redD redG hH hT hB where
  splitRees_over := rees (forward redG) (forward redD) hH hT he
  splitGr_over := graded (forward redG) (forward redD) hH hT he
  barRees_over := rees (bar_forward redG) (bar_forward redD) hB hH π.pullExt_barExt
  barGr_over := graded (bar_forward redG) (bar_forward redD) hB hH π.pullExt_barExt

theorem isogeny (hπ : CentralIsogeny π) :
    Commutes redD redG (HeightIsogeny.pullExt redD redG hπ) (HeightIsogeny.pullT redD redG hπ)
      (HeightIsogeny.pullH redD redG hπ) :=
  commutes redD redG _ _ _ (theoremA_central redD redG π hπ)

theorem levi (hπ : IsLevi (π.scalarExtension (AlgebraicClosure K))) :
    Commutes redD redG (half_preserves (HeightLevi.pullExt redD redG hπ))
      (half_preserves (HeightLevi.pullT redD redG hπ))
      (half_preserves (HeightLevi.pullH redD redG hπ)) :=
  commutes redD redG _ _ _ (splitting_levi redD redG π hπ)

end
end PhaseTwo.HeightNatural
