import PhaseTwo.ManuscriptEarlyProjectiveScheme

/-! # Matrix multiplication in the restricted square -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

open scoped TensorProduct
open Algebra.TensorProduct
variable (K)

theorem comul (i j k l : I) :
    (group K).Δ (entry K i j k l) =
      ∑ u, ∑ v, entry K i u v l ⊗ₜ[K] entry K u j k v := by
  let P := Coord K ⊗[K] Coord K
  let x := chart K P includeLeft
  let y := chart K P includeRight
  refine (eval_entry K (x*y) i j k l).trans ?_
  rw [Ratios.mul,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change (entry K i u v l ⊗ₜ[K] (1 : Coord K)) * ((1 : Coord K) ⊗ₜ[K] entry K u j k v) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

def tangent : (group K).lie →ₗ[K] Space K where
  toFun x := Matrix.of fun a b => x.val.lin (entry K a.1 b.1 b.2 a.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tangent_apply (x : (group K).lie) (i j k l : I) :
    tangent K x (i,l) (j,k) = x.val.lin (entry K i j k l) := rfl

theorem tangent_square [CharP K 2] (x : (group K).lie) :
    tangent K ((group K).rsq x) = tangent K x * tangent K x := by
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [tangent_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  change (x.val * x.val).lin (entry K i j k l) = _
  rw [(group K).dual_right,comul]
  simp only [map_sum,CharTwo.slice_tmul,map_smul,smul_eq_mul,tangent_apply]

end
end PhaseTwo.Manuscript.Projective
