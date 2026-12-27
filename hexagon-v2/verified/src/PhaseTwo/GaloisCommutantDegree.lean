import PhaseTwo.GaloisCommutantLabel

/-! # The degree of the field of a geometric label -/
namespace PhaseTwo.GaloisBlock.System
noncomputable section
open CharTwo PhaseTwo.GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (s : System K E R I)

variable [FiniteDimensional K E]

def orbitStabilizer (i : I) : (s.orbit i) × (s.stabilizer i) ≃ (E ≃ₐ[K] E) where
  toFun p := s.representative i p.1 * p.2.val
  invFun σ :=
    let j : s.orbit i := ⟨s.move σ i,s.mem_orbit.mpr ⟨σ,rfl⟩⟩
    (j,⟨(s.representative i j)⁻¹ * σ,s.move_equal (s.representative_apply i j).symm⟩)
  left_inv := by
    rintro ⟨j,τ⟩
    have h : (⟨s.move (s.representative i j * τ.val) i,
        s.mem_orbit.mpr ⟨_,rfl⟩⟩ : s.orbit i) = j := by
      apply Subtype.ext
      dsimp
      rw [s.move_mul,s.mem_stabilizer.mp τ.property,s.representative_apply]
    refine Prod.ext h (Subtype.ext ?_)
    dsimp only
    rw [h,inv_mul_cancel_left]
  right_inv σ := mul_inv_cancel_left _ _

theorem orbit_card (i : I) : (s.orbit i).card * Nat.card (s.stabilizer i) =
    Nat.card (E ≃ₐ[K] E) := by
  have h := Nat.card_congr (s.orbitStabilizer i)
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥(s.orbit i)),Fintype.card_coe] at h

theorem field_degree [IsGalois K E] (i : I) :
    Module.finrank K (s.field i) = (s.orbit i).card := by
  have h := s.orbit_card i
  rw [← IntermediateField.finrank_fixedField_eq_card,IsGalois.card_aut_eq_finrank] at h
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := s.field i) (M := E))
  rw [Module.finrank_mul_finrank]
  exact h.symm

end
end PhaseTwo.GaloisBlock.System
