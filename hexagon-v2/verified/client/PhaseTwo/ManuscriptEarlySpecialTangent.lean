import PhaseTwo.ManuscriptEarlySpecialCoordinates
import CharTwo.LocalAd

/-! # Tangent matrices and their restricted squares -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial
variable (K) (n : ℕ)

theorem comul (i j : I n) :
    (group K n).Δ (entry K n i j) = ∑ k, entry K n i k ⊗ₜ[K] entry K n k j := by
  let P := Coord K n ⊗[K] Coord K n
  let x := chart K n P includeLeft
  let y := chart K n P includeRight
  refine (eval_entry K n (x*y) i j).trans ?_
  rw [mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (entry K n i k ⊗ₜ[K] (1 : Coord K n)) * ((1 : Coord K n) ⊗ₜ[K] entry K n k j) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

def tangent : (group K n).lie →ₗ[K] MatrixN n K where
  toFun x := Matrix.of fun i j => x.val.lin (entry K n i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tangent_apply (x : (group K n).lie) (i j : I n) :
    tangent K n x i j = x.val.lin (entry K n i j) := rfl

theorem tangent_square [CharP K 2] (x : (group K n).lie) :
    tangent K n ((group K n).rsq x) = tangent K n x * tangent K n x := by
  ext i j
  rw [tangent_apply,Matrix.mul_apply]
  change (x.val * x.val).lin (entry K n i j) = _
  rw [(group K n).dual_right,comul]
  simp only [map_sum,CharTwo.slice_tmul,map_smul,smul_eq_mul,tangent_apply]

theorem tangent_injective : Function.Injective (tangent K n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (i j : I n) : x.val.lin (entry K n i j) = 0 := by
    rw [← tangent_apply,hx]; rfl
  apply Subtype.ext
  apply Dual.ext
  intro a
  change x.val.lin a = 0
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K n) a
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,
      ((mem_lie _).mp x.property).one,smul_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f t hf =>
    have he : x.val.lin (quotient K n (X t)) = 0 := h t.1 t.2
    change x.val.lin (quotient K n (f * X t)) = 0
    rw [map_mul,x.property,he,hf,mul_zero,mul_zero,add_zero]

end
end PhaseTwo.Manuscript.Special
