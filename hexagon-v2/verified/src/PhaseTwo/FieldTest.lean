import CharTwo.ScalarAction

/-! # Restricting and extending test points along a field inclusion -/
namespace PhaseTwo.FieldTest
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K L B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {R : Type} [CommRing R] [Algebra L R]

include h in
theorem ext {p q : C →ₐ[L] R} (e : ∀ b, p (j b) = q (j b)) : p = q := by
  apply AlgHom.ext
  intro x
  obtain ⟨s,hs⟩ := h.expand x
  conv_lhs => rw [← hs]
  conv_rhs => rw [← hs]
  simp only [map_sum,map_smul,e]

variable [Algebra K R] [IsScalarTower K L R]

def lift (p : B →ₐ[K] R) : C →ₐ[L] R :=
  (Scalar.extend L p).comp h.equiv.symm.toAlgHom

theorem lift_apply (p : B →ₐ[K] R) (b : B) : lift h p (j b) = p b := by
  change Scalar.extend L p (h.equiv.symm (j b)) = _
  rw [← h.equiv_one, AlgEquiv.symm_apply_apply,Scalar.extend_one]

def points : (B →ₐ[K] R) ≃ (C →ₐ[L] R) where
  toFun := lift h
  invFun := h.point
  left_inv p := AlgHom.ext fun b => lift_apply h p b
  right_inv q := ext h fun b => lift_apply h (h.point q) b

theorem point_injective : Function.Injective (h.point (R := R)) :=
  (points h).symm.injective

end
end PhaseTwo.FieldTest
