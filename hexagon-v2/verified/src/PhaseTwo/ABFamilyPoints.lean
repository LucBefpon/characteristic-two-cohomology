import PhaseTwo.ABFamilyAction

/-! # The scheme-valued point description of a family -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A R T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {S : Type} [CommRing S] [Algebra K S]
    {U : Type} [CommRing U] [Algebra K U]
open Algebra.TensorProduct

/-- Product with a trivial parameter action preserves the parameter. -/
theorem action_point (X : G.AlgebraAction R) (r : S →ₐ[K] U) (p : R →ₐ[K] U)
    (g : G.Point U) :
    (action S X).point (productMap r p) g = productMap r (X.point p g) := by
  apply Algebra.TensorProduct.ext'
  intro s x
  change productMap (productMap r p) g.eval (coaction S X (s ⊗ₜ[K] x)) = _
  rw [coaction, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, productMap_apply_tmul, AlgebraAction.point_def]
  generalize X.ρ x = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, mul_add]
  | tmul x a =>
    rw [Algebra.TensorProduct.assoc_symm_tmul, productMap_apply_tmul,
      productMap_apply_tmul, productMap_apply_tmul, mul_assoc]

/-- A test point on the parameter and one on the target give a point
of the source via a family of morphisms. -/
def value (f : S ⊗[K] R →ₐ[S] S ⊗[K] T) (r : S →ₐ[K] U) (p : T →ₐ[K] U) :
    R →ₐ[K] U :=
  ((productMap r p).comp (f.restrictScalars K)).comp includeRight

theorem along_value (f : S ⊗[K] R →ₐ[S] S ⊗[K] T) (r : S →ₐ[K] U) (p : T →ₐ[K] U) :
    (productMap r p).comp (f.restrictScalars K) = productMap r (value f r p) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro s
    change productMap r p (f (algebraMap S (S ⊗[K] R) s)) =
      productMap r (value f r p) (s ⊗ₜ[K] 1)
    rw [f.commutes]
    change productMap r p (s ⊗ₜ[K] 1) = _
    rw [productMap_apply_tmul, productMap_apply_tmul, map_one, map_one]
  · apply AlgHom.ext
    intro x
    change value f r p x = productMap r (value f r p) (1 ⊗ₜ[K] x)
    rw [productMap_apply_tmul, map_one, one_mul]

theorem product_decompose (p : S ⊗[K] T →ₐ[K] U) :
    productMap (p.comp includeLeft) (p.comp includeRight) = p := by
  apply Algebra.TensorProduct.ext'
  intro s t
  rw [productMap_apply_tmul, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul,
    includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul]

/-- Scheme equivariance is exactly pointwise equivariance for every
test algebra, every parameter and every test point of the target. -/
theorem test_iff (X : G.AlgebraAction R) (Y : G.AlgebraAction T)
    (f : S ⊗[K] R →ₐ[S] S ⊗[K] T) :
    (action S X).Equivariant (action S Y) (f.restrictScalars K) ↔
      ∀ (B : Type) [CommRing B] [Algebra K B] (r : S →ₐ[K] B) (p : T →ₐ[K] B) (g : G.Point B),
        value f r (Y.point p g) = X.point (value f r p) g := by
  constructor
  · intro h B _ _ r p g
    have ht := h (productMap r p) g
    rw [action_point, along_value, along_value, action_point] at ht
    apply AlgHom.ext
    intro x
    have he := DFunLike.congr_fun ht ((1 : S) ⊗ₜ[K] x)
    rwa [productMap_apply_tmul, productMap_apply_tmul, map_one, one_mul, one_mul] at he
  · intro h B _ _ p g
    rw [← product_decompose p, action_point, along_value, along_value, action_point, h]

end
end PhaseTwo.ABFamily
