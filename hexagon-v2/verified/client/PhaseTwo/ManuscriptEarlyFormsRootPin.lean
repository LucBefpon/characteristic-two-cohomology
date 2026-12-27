import PhaseTwo.ManuscriptEarlyFormsRootSymmetric
import PhaseTwo.ManuscriptEarlyFormsMatch

/-! # The rank-one Gauss law with its characteristic zero signs -/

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

variable [IsAlgClosed L]

theorem gauss (P : D.Parameter a) (M : D.Parameter (-a)) (ha : a ∈ E.roots)
    (h : E.Reflects a g) (he : M.u 1 = P.u 1 * g * P.u 1) (z : Lˣ) :
    M.u z = P.u (↑(z⁻¹) : L) * g * D.T.τ (cocharacter (E.coroot a) z) * P.u (↑(z⁻¹) : L) := by
  obtain ⟨t,ht⟩ := root_value ha z⁻¹
  have hh := congrArg (MulAut.conj (D.T.τ t)) he
  rw [map_mul,map_mul,MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,M.scales,P.scales,
    h.conjugate,character_neg,ht,inv_inv,mul_one,mul_one,← mul_assoc] at hh
  exact hh

variable [Algebra.FiniteType L B] [IsDomain B]

variable (p : Geometry E)
include p in
theorem Geometry.pins : Nonempty (Pins E) := by
  have single (i : D.P) (hi : i ∈ E.roots) : Nonempty (Pin E i) := by
    obtain ⟨P,M,hg⟩ := p.symmetric hi
    refine ⟨⟨P.stretch (-1),M,_,gauss _ _ hi hg ?_⟩⟩
    change M.u 1 = P.u (-1*1) * (P.u 1 * M.u 1 * P.u 1) * P.u (-1*1)
    rw [mul_one,← Parameter.inv P]
    simp only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one]
  exact ⟨fun i hi => Classical.choice (single i hi)⟩

end
end PhaseTwo.Manuscript.Forms
