import CharTwo.RelativeFrobenius

/-! # Tensor coefficients and reduction after base change -/
namespace CharTwo
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B R : Type} [Field K]

section
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

def slice (u : A →ₗ[K] K) : A ⊗[K] B →ₗ[K] B :=
  (TensorProduct.lid K B).toLinearMap.comp (u.rTensor B)

@[simp] theorem slice_tmul (u : A →ₗ[K] K) (x : A) (y : B) :
    slice u (x ⊗ₜ[K] y) = u x • y := by
  rw [slice, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul]

theorem slice_ext {s t : A ⊗[K] B} (h : ∀ u : A →ₗ[K] K, slice u s = slice u t) :
    s = t := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h (b.coord i)

theorem slice_natural {M : Type} [AddCommGroup M] [Module K M]
    (u : A →ₗ[K] K) (v : B →ₗ[K] M) (x : A ⊗[K] B) :
    v (slice u x) = slice u (v.lTensor A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [slice_tmul, map_smul, LinearMap.lTensor_tmul, slice_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem slice_map {M : Type} [AddCommGroup M] [Module K M]
    (f : A →ₗ[K] M) (u : M →ₗ[K] K) (x : A ⊗[K] B) :
    slice u (f.rTensor B x) = slice (u.comp f) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [LinearMap.rTensor_tmul, slice_tmul, slice_tmul, LinearMap.comp_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end

theorem reduced_of_sq [CommRing R] (h : ∀ a : R, a ^ 2 = 0 → a = 0) : IsReduced R := by
  constructor
  rintro x ⟨n, hn⟩
  induction n with
  | zero =>
    rw [pow_zero] at hn
    exact (mul_one x).symm.trans ((congrArg (x * ·) hn).trans (mul_zero _))
  | succ n ih =>
    by_cases h' : n = 0
    · subst n
      simpa using hn
    · apply ih
      apply h
      rw [← pow_mul]
      exact pow_eq_zero_of_le (by omega : n + 1 ≤ n * 2) hn

namespace AffineGroup
variable [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

theorem slice_sq {u v : A →ₗ[K] K} (h : ∀ a, v (a ^ 2) = u a ^ 2) (t : A ⊗[K] B) :
    slice v (t ^ 2) = (slice u t) ^ 2 := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [Algebra.TensorProduct.tmul_pow, slice_tmul, h, slice_tmul, smul_pow]
  | add x y hx hy => rw [add_sq K, map_add, hx, hy, map_add, add_sq K]

variable {G : AffineGroup K A} [Algebra.FiniteType K A]

theorem Smooth.tensor_reduced (s : G.Smooth) (B : Type) [CommRing B] [Algebra K B] [IsReduced B] :
    IsReduced (A ⊗[K] B) := by
  apply reduced_of_sq
  intro t ht
  apply slice_ext
  intro u
  obtain ⟨v, hv⟩ := s.dual_square u
  rw [map_zero]
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← slice_sq hv, ht, map_zero]

end AffineGroup
end
end CharTwo
