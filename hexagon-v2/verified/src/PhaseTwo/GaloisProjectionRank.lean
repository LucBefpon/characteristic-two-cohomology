import PhaseTwo.GaloisProjectionRange

/-! # Ranks of the actual descended summands, including infinite cardinals -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo CharTwo.AffineGroup GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
variable {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (p : E ⊗[K] R →ₗ[E] E ⊗[K] R)
    (h : ∀ σ : E ≃ₐ[K] E, GaloisAction.conjugate σ p = p)
variable [IsGalois K E]


open Module

theorem ofFixed_rank : Module.rank K (LinearMap.range (ofFixed p h)) =
    Module.rank E (LinearMap.range p) := by
  have he := (rangeEquiv p h).rank_eq
  rwa [Module.rank_baseChange,Cardinal.lift_id] at he

theorem ofFixed_ker_rank : Module.rank K (LinearMap.ker (ofFixed p h)) =
    Module.rank E (LinearMap.ker p) := by
  have he := (kerEquiv p h).rank_eq
  rwa [Module.rank_baseChange,Cardinal.lift_id] at he

theorem ofFixed_finrank : finrank K (LinearMap.range (ofFixed p h)) =
    finrank E (LinearMap.range p) := ABDimension.finrank_scalar (rangeEquiv p h)

theorem ofFixed_ker_finrank : finrank K (LinearMap.ker (ofFixed p h)) =
    finrank E (LinearMap.ker p) := ABDimension.finrank_scalar (kerEquiv p h)

theorem ofFixed_finite [Module.Finite E (LinearMap.range p)] :
    Module.Finite K (LinearMap.range (ofFixed p h)) :=
  ABDimension.descend_finite (rangeEquiv p h)

theorem ofFixed_ker_finite [Module.Finite E (LinearMap.ker p)] :
    Module.Finite K (LinearMap.ker (ofFixed p h)) :=
  ABDimension.descend_finite (kerEquiv p h)
end
end PhaseTwo.GaloisProjection
