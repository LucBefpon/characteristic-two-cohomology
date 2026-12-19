import CharTwo.Contraction
import CharTwo.ActionSubquotient

/-! # Equivariance of the entire polynomial differential -/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
open MvPolynomial
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- Extend a derivation in the first tensor factor, fixing the parameters. -/
def extendDeriv (A : Type) [CommRing A] [Algebra K A] (d : Derivation K B B) :
    Derivation K (B ⊗[K] A) (B ⊗[K] A) where
  toLinearMap := d.toLinearMap.rTensor A
  map_one_eq_zero' := by
    change d.toLinearMap.rTensor A ((1 : B) ⊗ₜ[K] (1 : A)) = 0
    rw [LinearMap.rTensor_tmul]
    change d 1 ⊗ₜ[K] (1 : A) = 0
    rw [d.map_one_eq_zero, TensorProduct.zero_tmul]
  leibniz' s t := by
    induction s using TensorProduct.inductionOn with
    | add s u hs hu =>
      rw [add_mul, map_add, hs, hu, map_add, add_smul, smul_add, add_add_add_comm]
    | tmul b a =>
      induction t using TensorProduct.inductionOn with
      | add t u ht hu =>
        rw [mul_add, map_add, ht, hu, map_add, add_smul, smul_add, add_add_add_comm]
      | tmul c e =>
        rw [tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          smul_eq_mul, smul_eq_mul, tmul_mul_tmul, tmul_mul_tmul, mul_comm e]
        change d (b * c) ⊗ₜ[K] (a * e) = _
        rw [Derivation.leibniz, TensorProduct.add_tmul]
        rfl

@[simp] theorem extendDeriv_tmul (d : Derivation K B B) (b : B) (a : A) :
    extendDeriv A d (b ⊗ₜ[K] a) = d b ⊗ₜ[K] a := LinearMap.rTensor_tmul _ _ _ _

namespace AffineGroup
variable (G : AffineGroup K A)

theorem extendDeriv_input (d : Derivation K B B) :
    (extendDeriv A d).toLinearMap.comp (G.input B).eval.toLinearMap = 0 := by
  apply LinearMap.ext
  intro a
  change extendDeriv A d ((1 : B) ⊗ₜ[K] a) = 0
  rw [extendDeriv_tmul, d.map_one_eq_zero, TensorProduct.zero_tmul]

theorem extendDeriv_inv (d : Derivation K B B) :
    (extendDeriv A d).toLinearMap.comp (G.input B)⁻¹.eval.toLinearMap = 0 := by
  apply LinearMap.ext
  intro a
  exact LinearMap.congr_fun (G.extendDeriv_input d) (G.σ a)

theorem extendDeriv_adj (d : Derivation K B B) (L : A →ₗ[K] B ⊗[K] A) :
    (extendDeriv A d).toLinearMap.comp (G.adj (G.input B) L) =
      G.adj (G.input B) ((extendDeriv A d).toLinearMap.comp L) := by
  rw [adj, deriv_conv, deriv_conv, extendDeriv_input, extendDeriv_inv, conv_zero_left,
    conv_zero_right, add_zero, zero_add]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A]

theorem adjoint_chain_linear (a : A) :
    extendDeriv A G.polyD.d (G.adjCoact (G.linearJet a)) =
      G.adjCoact (G.polyD.d (G.linearJet a)) := by
  let D := extendDeriv A G.polyD.d
  let p : G.Q →ₐ[K] G.Q ⊗[K] A := includeLeft
  have he : D.toLinearMap.comp (G.vector p) = G.conv (G.vector p) (G.vector p) := by
    apply LinearMap.ext
    intro b
    rw [← vector_square]
    exact extendDeriv_tmul _ _ _
  rw [vector_square, adjCoact_vector]
  change (D.toLinearMap.comp (G.vector G.adjCoact)) a = _
  dsimp only [D]
  rw [adjCoact_vector, extendDeriv_adj, adj_product, he]

theorem adjoint_chain (p : G.Q) :
    extendDeriv A G.polyD.d (G.adjCoact p) = G.adjCoact (G.polyD.d p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | mul_X p i hp =>
    have hi : extendDeriv A G.polyD.d (G.adjCoact (X i)) = G.adjCoact (G.polyD.d (X i)) := by
      rw [← G.linearJet_coordLift, adjoint_chain_linear]
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hi, hp, Differential.product,
      map_add, map_mul, map_mul]

theorem adjoint_action_d (u : G.Dual) (p : G.Q) :
    G.adjoint.rep.action u (G.polyD.d p) = G.polyD.d (G.adjoint.rep.action u p) := by
  change Bar.FiniteGroup.slice u.lin (G.adjCoact (G.polyD.d p)) =
    G.polyD.d (Bar.FiniteGroup.slice u.lin (G.adjCoact p))
  rw [← G.adjoint_chain]
  exact Bar.FiniteGroup.slice_map u.lin G.polyD.d.toLinearMap (G.adjCoact p)

end AffineGroup
end
end CharTwo
