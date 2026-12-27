import PhaseTwo.SplitFieldLevi

/-! # Compatibility of the charts of a Levi and the ambient group after relative twist -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open UpperField
open CharTwo.AstraSprint.Levi (IsLevi)
variable {K A B L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {H : AffineGroup K A} {G : AffineGroup K B} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {ι : H.Hom G}
    (redH : H.Reductive) (red : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
variable {r : ℕ} {τ : (splitTorus K r).Hom H} (h : SplitMaximal L τ)

theorem chart_composite :
    Matches ((composite redH red hι h).flag red)
      (ι.frobeniusTwist.comp (twistChart τ)) := by
  intro t
  rw [FrobeniusAction.scalar_comp,← (composite redH red hι h).chart red t]
  change (ι.frobeniusTwist.scalarExtension L).point
    (((twistChart τ).scalarExtension L).point (squared K t)) = _
  rw [h.matches redH t,← h.chart redH t,FrobeniusAction.scalar_comp]
  change ((ι.frobeniusTwist.scalarExtension L).comp
    (H.relativeFrobenius.scalarExtension L)).point (R := L) ((τ.scalarExtension L).point (parameter K t)) = _
  rw [← FrobeniusAction.scalar_comp,ι.frobeniusTwist_comp_relativeFrobenius,
    FrobeniusAction.scalar_comp]
  rfl

end
end PhaseTwo.SplitField
