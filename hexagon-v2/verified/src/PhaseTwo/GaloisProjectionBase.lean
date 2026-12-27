import CharTwo.TensorCoefficients
import Mathlib.FieldTheory.Galois.Infinite

/-! # Galois-fixed vectors of tensor products in arbitrary dimension -/

namespace PhaseTwo.GaloisProjection
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K E M N : Type} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]


def coefficient (K E : Type) [Field K] [Field E] [Algebra K E] : E →ₗ[K] K :=
  (Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:E) ≠ 0)).choose

theorem coefficient_one (K E : Type) [Field K] [Field E] [Algebra K E] :
    coefficient K E 1 = 1 :=
  (Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:E) ≠ 0)).choose_spec

theorem coefficient_ground (E : Type) [Field E] [Algebra K E] (a : K) :
    coefficient K E (algebraMap K E a) = a := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,coefficient_one,smul_eq_mul,mul_one]

theorem one_injective (E : Type) [Field E] [Algebra K E] :
    Function.Injective (fun x : M => (1:E) ⊗ₜ[K] x) := by
  intro x y he
  have h := congrArg (CharTwo.slice (coefficient K E)) he
  simpa only [slice_tmul,coefficient_one,one_smul] using h

theorem base_injective (E : Type) [Field E] [Algebra K E] :
    Function.Injective (LinearMap.baseChange E : (M →ₗ[K] N) → (E ⊗[K] M →ₗ[E] E ⊗[K] N)) := by
  intro p q h
  apply LinearMap.ext
  intro x
  exact one_injective E (LinearMap.congr_fun h ((1:E) ⊗ₜ[K] x))

def value (u : M →ₗ[K] K) : E ⊗[K] M →ₗ[K] E :=
  (CharTwo.slice u).comp (TensorProduct.comm K E M).toLinearMap

theorem value_tmul (u : M →ₗ[K] K) (c : E) (x : M) :
    value u (c ⊗ₜ[K] x) = u x • c := by
  rw [value,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.comm_tmul,slice_tmul]

theorem value_cross (u : M →ₗ[K] K) (v : E →ₗ[K] K) (z : E ⊗[K] M) :
    u (CharTwo.slice v z) = v (value u z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x => rw [slice_tmul,value_tmul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem value_action (u : M →ₗ[K] K) (σ : E ≃ₐ[K] E) (z : E ⊗[K] M) :
    σ (value u z) = value u (σ.toLinearMap.rTensor M z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c x => rw [value_tmul,LinearMap.rTensor_tmul,value_tmul,map_smul]; rfl

theorem fixed_one [IsGalois K E] (z : E ⊗[K] M)
    (h : ∀ σ : E ≃ₐ[K] E, σ.toLinearMap.rTensor M z = z) :
    (1:E) ⊗ₜ[K] CharTwo.slice (coefficient K E) z = z := by
  apply (TensorProduct.comm K E M).injective
  apply CharTwo.slice_ext
  intro u
  change value u ((1:E) ⊗ₜ[K] CharTwo.slice (coefficient K E) z) = value u z
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (value u z)).mpr
    (fun σ => (value_action u σ z).trans (congrArg _ (h σ)))
  rw [value_tmul,value_cross,← ha,coefficient_ground,Algebra.algebraMap_eq_smul_one]
end
end PhaseTwo.GaloisProjection
