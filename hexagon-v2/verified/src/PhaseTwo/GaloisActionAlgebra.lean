import PhaseTwo.GaloisAction

/-! # The semilinear action on the endomorphism algebra -/

noncomputable section
namespace PhaseTwo.GaloisAction

open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (σ τ : E ≃ₐ[K] E) (φ ψ : (E ⊗[K] R) →ₗ[E] E ⊗[K] R)

theorem conjugate_one : conjugate (1 : E ≃ₐ[K] E) φ = φ := by
  apply LinearMap.ext
  intro x
  rw [conjugate_formula,permute_one]
  change φ (permute (1 : E ≃ₐ[K] E) x) = _
  rw [permute_one]

theorem conjugate_mul : conjugate (σ * τ) φ = conjugate σ (conjugate τ φ) := by
  apply LinearMap.ext
  intro x
  have e : (σ * τ).symm = τ.symm * σ.symm := mul_inv_rev σ τ
  rw [conjugate_formula,e,permute_mul,permute_mul,conjugate_formula,conjugate_formula]

theorem conjugate_id :
    conjugate σ (LinearMap.id : (E ⊗[K] R) →ₗ[E] E ⊗[K] R) = LinearMap.id := by
  apply LinearMap.ext
  exact permute_symm σ

theorem conjugate_comp :
    conjugate σ (φ.comp ψ) = (conjugate σ φ).comp (conjugate σ ψ) := by
  apply LinearMap.ext
  intro x
  rw [conjugate_formula,LinearMap.comp_apply,LinearMap.comp_apply,
    conjugate_formula σ ψ,conjugate_permute]

theorem conjugate_sum {ι : Type} (s : Finset ι)
    (f : ι → (E ⊗[K] R) →ₗ[E] E ⊗[K] R) :
    conjugate σ (∑ i ∈ s, f i) = ∑ i ∈ s, conjugate σ (f i) := by
  apply LinearMap.ext
  intro x
  simp only [conjugate_formula,LinearMap.sum_apply,map_sum]

theorem conjugate_zero :
    conjugate σ (0 : (E ⊗[K] R) →ₗ[E] E ⊗[K] R) = 0 := by
  apply LinearMap.ext
  intro x
  rw [conjugate_formula,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem conjugate_add : conjugate σ (φ + ψ) = conjugate σ φ + conjugate σ ψ := by
  apply LinearMap.ext
  intro x
  simp only [conjugate_formula,LinearMap.add_apply,map_add]

theorem conjugate_smul (a : E) : conjugate σ (a • φ) = σ a • conjugate σ φ := by
  apply LinearMap.ext
  intro x
  simp only [conjugate_formula,LinearMap.smul_apply,permute_smul]

theorem conjugate_eq_iff : conjugate σ φ = ψ ↔
    ∀ x, permute σ (φ x) = ψ (permute σ x) := by
  constructor
  · rintro rfl x
    exact (conjugate_permute σ φ x).symm
  intro h
  apply LinearMap.ext
  intro x
  rw [conjugate_formula,h,permute_symm]

theorem conjugate_injective :
    Function.Injective (conjugate σ (R := R)) := by
  intro f g h
  have e := congrArg (conjugate σ⁻¹) h
  rwa [← conjugate_mul,← conjugate_mul,inv_mul_cancel,conjugate_one,conjugate_one] at e

end PhaseTwo.GaloisAction
