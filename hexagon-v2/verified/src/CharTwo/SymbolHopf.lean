import CharTwo.SymbolComparison
import CharTwo.LieFirst

/-!
# The inversion differential for an arbitrary affine group scheme

Coproduct, counit and antipode give the order-two expansion of the transfer
without an embedding into a general linear group. All equalities hold in the
coordinate algebra. No smoothness or rational-point hypothesis is needed.
-/

namespace CharTwo.AffineGroup
open Symbol
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

include G in
theorem coordinate_nontrivial : Nontrivial A := by
  refine ⟨0, 1, fun h => ?_⟩
  exact zero_ne_one ((map_zero G.ε).symm.trans ((congrArg G.ε h).trans (map_one G.ε)))

include G in
theorem coordinate_char [CharP K 2] : CharP A 2 := by
  let := G.coordinate_nontrivial
  exact (Algebra.charP_iff K A 2).mp inferInstance

/-- The constant term in the coordinate algebra. -/
def residueMap : A →ₗ[K] A := ((Algebra.ofId K A).comp G.ε).toLinearMap

@[simp] theorem residueMap_apply (a : A) :
    G.residueMap a = algebraMap K A (G.ε a) := rfl

/-- Remove the constant term at the identity. -/
def centered : A →ₗ[K] A := LinearMap.id - G.residueMap

@[simp] theorem centered_apply (a : A) :
    G.centered a = a - algebraMap K A (G.ε a) := rfl

theorem centered_mem (a : A) : G.centered a ∈ G.m := by
  rw [mem_m, centered_apply, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

theorem centered_eq {a : A} (ha : a ∈ G.m) : G.centered a = a := by
  rw [centered_apply, (G.mem_m _).mp ha, map_zero, sub_zero]

theorem centered_scalar (c : K) : G.centered (algebraMap K A c) = 0 := by
  rw [centered_apply, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

def centeredInv : A →ₗ[K] A := G.centered.comp G.σ.toLinearMap

theorem centeredInv_apply (a : A) : G.centeredInv a = G.centered (G.σ a) := rfl

theorem centered_pair (t : A ⊗[K] A) :
    pair G.centeredInv G.centered t =
      pair G.σ.toLinearMap (LinearMap.id : A →ₗ[K] A) t -
      pair G.σ.toLinearMap G.residueMap t -
      pair G.residueMap (LinearMap.id : A →ₗ[K] A) t +
      pair G.residueMap G.residueMap t := by
  induction t using TensorProduct.inductionOn with
  | add t v ht hv =>
    rw [map_add, ht, hv, map_add, map_add, map_add, map_add]
    ring
  | tmul a b =>
    simp only [pair_tmul, centeredInv_apply, centered_apply, counit_inv,
      LinearMap.id_apply, residueMap_apply, AlgHom.toLinearMap_apply]
    ring

theorem centered_conv_mem (t : A ⊗[K] A) :
    pair G.centeredInv G.centered t ∈ G.m ^ 2 := by
  induction t using TensorProduct.inductionOn with
  | add t v ht hv => rw [map_add]; exact (G.m ^ 2).add_mem ht hv
  | tmul a b =>
    rw [pair_tmul, centeredInv_apply, pow_two]
    exact Ideal.mul_mem_mul (G.centered_mem _) (G.centered_mem _)

theorem sigma_conv (a : A) :
    G.conv G.σ.toLinearMap (LinearMap.id : A →ₗ[K] A) a = G.residueMap a :=
  (pair_productMap G.σ (AlgHom.id K A) (G.Δ a)).trans (G.antipode a)

variable [CharP K 2]

theorem transfer_centered_pair (a : A) :
    transfer G.σ.toRingHom a = pair G.centeredInv G.centered (G.Δ a) := by
  rw [G.centered_pair]
  have h₁ : G.conv G.σ.toLinearMap G.residueMap = G.σ.toLinearMap := G.conv_mul_one _
  have h₂ : G.conv G.residueMap LinearMap.id = (LinearMap.id : A →ₗ[K] A) := G.conv_one_mul _
  have h₃ : G.conv G.residueMap G.residueMap = G.residueMap := G.conv_one_mul _
  change a + G.σ a = G.conv G.σ.toLinearMap LinearMap.id a -
    G.conv G.σ.toLinearMap G.residueMap a - G.conv G.residueMap LinearMap.id a +
    G.conv G.residueMap G.residueMap a
  have neg (x : A) : -x = x := neg_eq_iff_add_eq_zero.mpr (twice K x)
  rw [G.sigma_conv, h₁, h₂, h₃, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    sub_eq_add_neg, sub_eq_add_neg, neg, neg]
  calc
    _ = G.residueMap a + G.residueMap a + (a + G.σ a) := by rw [twice K, zero_add]
    _ = _ := by ring

/-- The full transfer lies in the square of the identity ideal. -/
theorem transfer_mem_sq (a : A) : transfer G.σ.toRingHom a ∈ G.m ^ 2 := by
  rw [G.transfer_centered_pair]
  exact G.centered_conv_mem _

/-- The hypotheses for the entire order-raising construction are automatic. -/
theorem inversionTangent : Tangent G.σ.toRingHom G.m where
  involutive := G.involutive
  residue a := by
    have he := G.transfer_mem_sq a
    exact (show G.m ^ 2 ≤ G.m by rw [pow_two]; exact Ideal.mul_le_left) he
  first a _ := G.transfer_mem_sq a

theorem inversion_raises {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    transfer G.σ.toRingHom a ∈ G.m ^ (q+1) := by
  let := G.coordinate_char
  exact G.inversionTangent.raises ha

end
end CharTwo.AffineGroup
