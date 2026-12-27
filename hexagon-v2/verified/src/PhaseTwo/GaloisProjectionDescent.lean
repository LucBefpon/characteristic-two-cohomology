import PhaseTwo.GaloisProjectionBase

/-! # Effective descent of arbitrary linear maps commuting with Galois -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K E M N : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable (p : E ⊗[K] M →ₗ[E] E ⊗[K] N)
    (h : ∀ (σ : E ≃ₐ[K] E) x, σ.toLinearMap.rTensor N (p x) = p (σ.toLinearMap.rTensor M x))


/-- Apply the operator to a ground vector and extract its ground coefficient.
No division by the extension degree occurs. -/
def descend (p : E ⊗[K] M →ₗ[E] E ⊗[K] N)
    (_h : ∀ (σ : E ≃ₐ[K] E) x, σ.toLinearMap.rTensor N (p x) = p (σ.toLinearMap.rTensor M x)) :
    M →ₗ[K] N :=
  (CharTwo.slice (coefficient K E)).comp
    ((p.restrictScalars K).comp (TensorProduct.mk K E M (1:E)))

variable [IsGalois K E]

theorem descend_one (x : M) : (1:E) ⊗ₜ[K] descend p h x = p ((1:E) ⊗ₜ[K] x) := by
  apply fixed_one (p ((1:E) ⊗ₜ[K] x))
  intro σ
  rw [h,LinearMap.rTensor_tmul,show σ.toLinearMap 1 = 1 from map_one σ]

theorem descend_base : (descend p h).baseChange E = p := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c x =>
    rw [LinearMap.baseChange_tmul,show c ⊗ₜ[K] descend p h x = c • ((1:E) ⊗ₜ[K] descend p h x) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],descend_one,← map_smul,
      TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem descend_unique (q : M →ₗ[K] N) : q.baseChange E = p ↔ q = descend p h := by
  exact ⟨fun hq => base_injective E (hq.trans (descend_base p h).symm),
    fun hq => hq.symm ▸ descend_base p h⟩
end
end PhaseTwo.GaloisProjection
