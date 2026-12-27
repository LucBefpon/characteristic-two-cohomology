import PhaseTwo.GaloisBlockIndex

/-! # The field of an individual geometric label -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

def stabilizer (i : I) : Subgroup (E ≃ₐ[K] E) where
  carrier := {σ | s.move σ i = i}
  one_mem' := s.move_one i
  mul_mem' {σ τ} hσ hτ := (s.move_mul σ τ i).trans ((congrArg (s.move σ) hτ).trans hσ)
  inv_mem' {σ} h := by
    have hh := congrArg (s.move σ⁻¹) h
    rw [← s.move_mul,inv_mul_cancel,s.move_one] at hh
    exact hh.symm

theorem mem_stabilizer {i : I} {σ : E ≃ₐ[K] E} :
    σ ∈ s.stabilizer i ↔ s.move σ i = i := Iff.rfl

def field (i : I) : IntermediateField K E := IntermediateField.fixedField (s.stabilizer i)

theorem mem_field {i : I} {x : E} : x ∈ s.field i ↔ ∀ σ, s.move σ i = i → σ x = x :=
  IntermediateField.mem_fixedField_iff _ _

theorem fixing_field [FiniteDimensional K E] (i : I) :
    (s.field i).fixingSubgroup = s.stabilizer i :=
  IntermediateField.fixingSubgroup_fixedField _

end
end PhaseTwo.GaloisBlock.System
