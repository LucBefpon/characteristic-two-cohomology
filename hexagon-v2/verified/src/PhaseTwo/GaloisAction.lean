import PhaseTwo.HeightAction

/-! # Conjugation by a field automorphism on a scalar extension -/

noncomputable section
namespace PhaseTwo.GaloisAction

open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (σ τ : E ≃ₐ[K] E) (φ ψ : (E ⊗[K] R) →ₗ[E] E ⊗[K] R)

def permute : E ⊗[K] R →ₐ[K] E ⊗[K] R :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K R)

theorem permute_tmul (a : E) (r : R) :
    permute σ (a ⊗ₜ[K] r) = σ a ⊗ₜ[K] r := by
  rw [permute, Algebra.TensorProduct.map_tmul]
  rfl

theorem permute_smul (a : E) (x : E ⊗[K] R) :
    permute σ (a • x) = σ a • permute σ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul b r =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,permute_tmul,permute_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,map_mul]

theorem permute_one (x : E ⊗[K] R) :
    permute (1 : E ≃ₐ[K] E) x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul a r => rw [permute_tmul,AlgEquiv.one_apply]

theorem permute_mul (x : E ⊗[K] R) :
    permute (σ * τ) x = permute σ (permute τ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add]
  | tmul a r => rw [permute_tmul,AlgEquiv.mul_apply,permute_tmul,permute_tmul]

theorem permute_symm (x : E ⊗[K] R) :
    permute σ (permute σ.symm x) = x := by
  change permute σ (permute σ⁻¹ x) = x
  rw [← permute_mul,mul_inv_cancel,permute_one]

theorem symm_permute (x : E ⊗[K] R) :
    permute σ.symm (permute σ x) = x :=
  permute_symm σ.symm x

def conjugate : (E ⊗[K] R) →ₗ[E] E ⊗[K] R where
  toFun x := permute σ (φ (permute σ.symm x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by rw [permute_smul,map_smul,permute_smul,σ.apply_symm_apply]; rfl

theorem conjugate_apply (x : E ⊗[K] R) :
    conjugate σ φ x =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K R)
        (φ (Algebra.TensorProduct.map σ.symm.toAlgHom (AlgHom.id K R) x)) := rfl

theorem conjugate_formula (x : E ⊗[K] R) :
    conjugate σ φ x = permute σ (φ (permute σ.symm x)) := rfl

theorem conjugate_permute (x : E ⊗[K] R) :
    conjugate σ φ (permute σ x) = permute σ (φ x) := by
  rw [conjugate_formula,symm_permute]

end PhaseTwo.GaloisAction
