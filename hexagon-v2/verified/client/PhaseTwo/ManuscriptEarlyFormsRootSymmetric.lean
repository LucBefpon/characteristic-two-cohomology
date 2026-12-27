import PhaseTwo.ManuscriptEarlyFormsRootRepresentative
import PhaseTwo.ManuscriptEarlyFormsRootOpposite

/-! # Opposite limits equate the two outside factors -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {a : D.P} {η : D.Y} {g : H.Point L}
open scoped Pointwise

variable [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

variable (p : Geometry E)
include p in
theorem Geometry.symmetric (ha : a ∈ E.roots) :
    ∃ P : D.Parameter a, ∃ M : D.Parameter (-a),
      E.Reflects a (P.u 1 * M.u 1 * P.u 1) := by
  obtain ⟨P,M,Q,hg⟩ := p.representative ha
  have hg' := reverse_reflection P Q M ha hg
  obtain ⟨R,hR⟩ := (p.upper _ ha).mul_mem ((p.upper _ ha).inv_mem (p.member Q 1)) (p.member P 1)
  have hc : Commute (P.u 1) ((Q.u 1)⁻¹) := by
    apply Commute.inv_right
    apply Parameter.commutes
    intro i j hi hj v hv
    rw [← add_smul,← Nat.cast_add] at hv
    exact p.support.multiple p.reduced ha _ (by omega) _ hv
  have hu : D.Contracts (E.coroot a) ((Q.u 1)⁻¹ * P.u 1) := by
    rw [← hR]
    exact R.contracted _ (by rw [(E.reflection _ ha).1];decide) _
  have he : (Q.u 1)⁻¹ * P.u 1 = 1 := by
    apply hu.limit.constant
    apply paired_limits hg hg' ha hu
    simp only [mul_assoc,mul_inv_cancel_left]
    exact hc
  have hh : Q.u 1 = P.u 1 := inv_mul_eq_one.mp he
  refine ⟨P,M,?_⟩
  rwa [hh] at hg

end
end PhaseTwo.Manuscript.Forms
