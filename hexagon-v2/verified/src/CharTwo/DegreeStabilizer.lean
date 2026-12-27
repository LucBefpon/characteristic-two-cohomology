import CharTwo.CoverStabilizer
import CharTwo.DegreeSquares

/-!
# Smoothness of the scheme stabilizer and the squares criterion

Full tangent rank gives lifts through every square-zero surjection.
In the reverse direction, reducedness gives rational descent of the
right invariants. This forces the outer field degree to be one.
-/
namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open Degree
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}

namespace OrbitRow
variable (h : Y.OrbitRow y f F D)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (red : G.Reductive) {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D)

include h red hr

theorem stabilizer_reduced_iff : IsReduced (Y.schemeStabilizer y).Coord ↔ e = 0 := by
  let := red.domain
  constructor
  · intro hred
    exact (h.field_equal_iff red hr).mp (h.fraction_of_reduced hred)
  · intro he
    rw [he,Nat.add_zero] at hr
    exact smooth_reduced _ (h.smooth_of_full_rank red.smooth hr)

theorem stabilizer_smooth_iff : (Y.schemeStabilizer y).scheme.Smooth ↔ e = 0 := by
  constructor
  · intro hu
    exact (h.stabilizer_reduced_iff red hr).mp (smooth_reduced _ hu)
  · intro he
    rw [he,Nat.add_zero] at hr
    intro R S _ _ _ _ p
    exact h.smooth_of_full_rank red.smooth hr p

/-- The full equality criterion, including smoothness of the
scheme stabilizer and normality of the reduced locus. -/
theorem squares_criterion :
    (↑(Y.pullOrbit y f).range : Set A) = squareSet (Y.orbitAt y).range ↔
      (Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B := by
  rw [h.image_squares red hr,h.stabilizer_smooth_iff red hr]

theorem coordinate_criterion :
    (↑(middle f).range : Set B) = {b | ∃ a : B, a^2 = b} ↔
      (Y.schemeStabilizer y).scheme.Smooth ∧ IsIntegrallyClosed B := by
  rw [← h.squares_criterion red hr,h.image_squares_iff red.smooth]
  constructor
  · intro eq b
    obtain ⟨a,ha⟩ := eq.le (show middle f b ∈ (↑(middle f).range : Set B) from ⟨b,rfl⟩)
    exact ⟨a,h.middle_injective ((h.middle_lower red.smooth a).trans ha)⟩
  · intro hs
    apply Set.Subset.antisymm
    · rintro _ ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := hs b
      exact ⟨a,(h.middle_lower red.smooth a).symm⟩
    · rintro _ ⟨a,rfl⟩
      exact ⟨_,h.middle_lower red.smooth a⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction

#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.squares_criterion
#print axioms CharTwo.AffineGroup.AlgebraAction.OrbitRow.coordinate_criterion
