import PhaseTwo.GaloisProjectionFixed
import PhaseTwo.GaloisProjectionSubmodule

/-! # The image and kernel of the descended map are effective forms -/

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


theorem ofFixed_range : (LinearMap.range (ofFixed p h)).baseChange E = LinearMap.range p :=
  (range_base E (ofFixed p h)).trans (congrArg LinearMap.range (ofFixed_base p h))

theorem ofFixed_ker : (LinearMap.ker (ofFixed p h)).baseChange E = LinearMap.ker p :=
  (ker_base E (ofFixed p h)).trans (congrArg LinearMap.ker (ofFixed_base p h))

theorem ofFixed_mem_range (x : R) :
    x ∈ LinearMap.range (ofFixed p h) ↔ (1:E) ⊗ₜ[K] x ∈ LinearMap.range p := by
  rw [← one_mem E (LinearMap.range (ofFixed p h)),ofFixed_range]

theorem ofFixed_mem_ker (x : R) :
    x ∈ LinearMap.ker (ofFixed p h) ↔ (1:E) ⊗ₜ[K] x ∈ LinearMap.ker p := by
  rw [← one_mem E (LinearMap.ker (ofFixed p h)),ofFixed_ker]

def changeEquiv {M : Type} [AddCommGroup M] [Module K M]
    (P : Submodule K M) (U : Submodule E (E ⊗[K] M)) (he : P.baseChange E = U) :
    E ⊗[K] P ≃ₗ[E] U :=
  (LinearEquiv.ofInjective (P.subtype.baseChange E) (ABDimension.injective_subtype E P)).trans
    (LinearEquiv.ofEq _ _ he)

def rangeEquiv : E ⊗[K] (LinearMap.range (ofFixed p h)) ≃ₗ[E] (LinearMap.range p) :=
  changeEquiv _ _ (ofFixed_range p h)

def kerEquiv : E ⊗[K] (LinearMap.ker (ofFixed p h)) ≃ₗ[E] (LinearMap.ker p) :=
  changeEquiv _ _ (ofFixed_ker p h)

theorem rangeEquiv_tmul (c : E) (x : LinearMap.range (ofFixed p h)) :
    (rangeEquiv p h (c ⊗ₜ[K] x)).val = c ⊗ₜ[K] x.val := rfl

theorem kerEquiv_tmul (c : E) (x : LinearMap.ker (ofFixed p h)) :
    (kerEquiv p h (c ⊗ₜ[K] x)).val = c ⊗ₜ[K] x.val := rfl

theorem ofFixed_preserves (P Q : Submodule K R)
    (hp : ∀ z ∈ P.baseChange E, p z ∈ Q.baseChange E) :
    ∀ x ∈ P, ofFixed p h x ∈ Q := by
  intro x hx
  rw [← one_mem E Q,ofFixed_one]
  exact hp _ ((one_mem E P x).mpr hx)
end
end PhaseTwo.GaloisProjection
