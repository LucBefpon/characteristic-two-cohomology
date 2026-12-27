import PhaseTwo.GaloisProjectionDescent
import PhaseTwo.GaloisAction

/-! # Fixed endomorphisms for the semilinear Galois conjugation action -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo CharTwo.AffineGroup GaloisAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
variable {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (p : E ⊗[K] R →ₗ[E] E ⊗[K] R)
    (h : ∀ σ : E ≃ₐ[K] E, GaloisAction.conjugate σ p = p)


theorem tensor_permute (σ : E ≃ₐ[K] E) (x : E ⊗[K] R) :
    σ.toLinearMap.rTensor R x = permute σ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul c y => rw [LinearMap.rTensor_tmul,permute_tmul]; rfl

include h in
theorem commutes (σ : E ≃ₐ[K] E) (x : E ⊗[K] R) :
    σ.toLinearMap.rTensor R (p x) = p (σ.toLinearMap.rTensor R x) := by
  rw [tensor_permute,tensor_permute,← conjugate_permute,h]

def ofFixed (p : E ⊗[K] R →ₗ[E] E ⊗[K] R)
    (h : ∀ σ : E ≃ₐ[K] E, GaloisAction.conjugate σ p = p) : R →ₗ[K] R :=
  descend p (commutes p h)

variable [IsGalois K E]

theorem ofFixed_base : (ofFixed p h).baseChange E = p :=
  descend_base p (commutes p h)

theorem ofFixed_one (x : R) : (1:E) ⊗ₜ[K] ofFixed p h x = p ((1:E) ⊗ₜ[K] x) :=
  descend_one p (commutes p h) x

theorem ofFixed_unique (q : R →ₗ[K] R) : q.baseChange E = p ↔ q = ofFixed p h :=
  descend_unique p (commutes p h) q

theorem ofFixed_idempotent (hp : p.comp p = p) :
    (ofFixed p h).comp (ofFixed p h) = ofFixed p h := by
  apply base_injective E
  rw [LinearMap.baseChange_comp,ofFixed_base,hp]
end
end PhaseTwo.GaloisProjection
