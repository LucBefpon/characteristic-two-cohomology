import PhaseTwo.GaloisActionAlgebra

/-! # Galois conjugation commutes with scalar-extended coactions
and preserves every scalar-extended filtration. -/

noncomputable section
namespace PhaseTwo.GaloisAction

open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {K E R : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    (σ τ : E ≃ₐ[K] E) (φ ψ : (E ⊗[K] R) →ₗ[E] E ⊗[K] R)

theorem permute_mem (W : Submodule K R) {x : E ⊗[K] R} (hx : x ∈ W.baseChange E) :
    permute σ x ∈ W.baseChange E := by
  obtain ⟨y,rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    rw [map_add,map_add]
    exact (W.baseChange E).add_mem hy hz
  | tmul c r =>
    refine ⟨σ c ⊗ₜ[K] r,?_⟩
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,permute_tmul]

theorem permute_mem_iff (W : Submodule K R) (x : E ⊗[K] R) :
    permute σ x ∈ W.baseChange E ↔ x ∈ W.baseChange E := by
  refine ⟨fun h => ?_,permute_mem σ W⟩
  simpa only [symm_permute] using permute_mem σ.symm W h

variable {φ}

theorem conjugate_preserves (W : Submodule K R)
    (hφ : ∀ x ∈ W.baseChange E, φ x ∈ W.baseChange E) :
    ∀ x ∈ W.baseChange E, conjugate σ φ x ∈ W.baseChange E :=
  fun x hx => permute_mem σ W (hφ (permute σ.symm x) (permute_mem σ.symm W hx))

def semi : (E ⊗[K] R) →ₛₗ[σ.toRingEquiv.toRingHom] E ⊗[K] R where
  toFun := permute σ
  map_add' := map_add (permute σ)
  map_smul' := permute_smul σ

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    (X : G.AlgebraAction R)

theorem fixed_coefficient (t : R ⊗[K] A) :
    TensorProduct.map (semi σ) (semi σ) (Scalar.tensor K E R A t) =
      Scalar.tensor K E R A t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul r a =>
    rw [Scalar.tensor_tmul,TensorProduct.map_tmul]
    change permute σ ((1 : E) ⊗ₜ[K] r) ⊗ₜ[E] permute σ ((1 : E) ⊗ₜ[K] a) = _
    rw [permute_tmul,permute_tmul,map_one]

theorem permute_coaction (x : E ⊗[K] R) :
    (HeightField.action E X).rep.coact (permute σ x) =
      TensorProduct.map (semi σ) (semi σ) ((HeightField.action E X).rep.coact x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a r =>
    have e : a ⊗ₜ[K] r = a • ((1:E) ⊗ₜ[K] r) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [e,permute_smul,permute_tmul,map_one,map_smul,map_smul,map_smulₛₗ]
    change σ a • HeightField.rho E X ((1:E) ⊗ₜ[K] r) =
      σ a • TensorProduct.map (semi σ) (semi σ) (HeightField.rho E X ((1:E) ⊗ₜ[K] r))
    rw [HeightField.rho_one,fixed_coefficient]

theorem permute_tensor (φ : (E ⊗[K] R) →ₗ[E] E ⊗[K] R)
    (z : (E ⊗[K] R) ⊗[E] (E ⊗[K] A)) :
    TensorProduct.map (semi σ) (semi σ) (TensorProduct.map φ LinearMap.id z) =
      TensorProduct.map (conjugate σ φ) LinearMap.id (TensorProduct.map (semi σ) (semi σ) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    change permute σ (φ x) ⊗ₜ[E] permute σ y =
      conjugate σ φ (permute σ x) ⊗ₜ[E] permute σ y
    rw [conjugate_permute]

theorem conjugate_intertwines
    (hφ : (HeightField.action E X).rep.Intertwines (HeightField.action E X).rep φ) :
    (HeightField.action E X).rep.Intertwines (HeightField.action E X).rep (conjugate σ φ) := by
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, permute σ y = x := ⟨_,permute_symm σ x⟩
  rw [conjugate_permute,permute_coaction,hφ,permute_tensor,permute_coaction]

end PhaseTwo.GaloisAction
