import PhaseTwo.GaloisCommutantField
import PhaseTwo.GaloisCommutantDefinition

/-! # Comparing scalars at different labels of one orbit -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

theorem move_equal {i : I} {σ τ : E ≃ₐ[K] E} (h : s.move σ i = s.move τ i) :
    τ⁻¹ * σ ∈ s.stabilizer i := by
  rw [s.mem_stabilizer,s.move_mul,h,← s.move_mul,inv_mul_cancel,s.move_one]

theorem field_equal {i : I} {σ τ : E ≃ₐ[K] E} (h : s.move σ i = s.move τ i)
    (x : s.field i) : σ x.val = τ x.val := by
  have hx := s.mem_field.mp x.property _ (s.mem_stabilizer.mp (s.move_equal h))
  rw [AlgEquiv.mul_apply] at hx
  have he := congrArg τ hx
  change τ (τ.symm (σ x.val)) = _ at he
  rwa [AlgEquiv.apply_symm_apply] at he

def labelValue (c : s.coefficients) (i : I) : s.field i :=
  ⟨c.val i,s.mem_field.mpr fun σ h => (c.property σ i).symm.trans (congrArg c.val h)⟩

theorem labelValue_coe (c : s.coefficients) (i : I) : (s.labelValue c i).val = c.val i := rfl

variable [FiniteDimensional K E]

def between {i j : I} (h : s.index i = s.index j) : E ≃ₐ[K] E :=
  (s.mem_orbit.mp (s.index_iff.mp h.symm)).choose

theorem between_apply {i j : I} (h : s.index i = s.index j) :
    s.move (s.between h) i = j :=
  (s.mem_orbit.mp (s.index_iff.mp h.symm)).choose_spec

def representative (i : I) (j : s.orbit i) : E ≃ₐ[K] E :=
  s.between (s.index_iff.mpr j.property).symm

theorem representative_apply (i : I) (j : s.orbit i) :
    s.move (s.representative i j) i = j.val := s.between_apply _

end
end PhaseTwo.GaloisBlock.System
