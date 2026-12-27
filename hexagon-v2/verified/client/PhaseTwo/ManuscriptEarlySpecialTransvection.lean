import PhaseTwo.ManuscriptEarlySpecialTorus
import PhaseTwo.ManuscriptEarlySpecialConnected
import CharTwo.LocalTorusContraction

/-! # The one-parameter matrix subgroups -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open Polynomial
variable (K) {i j : I n} (h : i ≠ j)

def trans (x : K) : (group K n).Point K :=
  (points K n K).symm (transvec h x)

theorem trans_matrix (x : K) :
    points K n K (trans K h x) = transvec h x := (points K n K).apply_symm_apply _

theorem trans_zero : trans K h 0 = 1 := by
  rw [trans,transvec,Matrix.SpecialLinearGroup.transvection_coeff_zero,map_one]

theorem trans_add (x y : K) : trans K h (x+y) = trans K h x * trans K h y := by
  rw [trans,transvec,Matrix.SpecialLinearGroup.transvection_add,map_mul]
  rfl

theorem trans_regular (a : Coord K n) :
    ∃ p : K[X], ∀ x, p.eval x = (trans K h x).eval a := by
  let z := (points K n K[X]).symm (transvec h X)
  refine ⟨z.eval a,fun x => ?_⟩
  have he : Point.extend (atScalar K x) z = trans K h x := by
    apply Point.ext
    apply hom_ext
    intro u v
    dsimp only [z]
    rw [Point.extend_eval,trans,points_symm_eval,points_symm_eval]
    rw [transvec_apply,transvec_apply,map_add]
    simp [apply_ite (atScalar K x),atScalar_apply]
  rw [← he,Point.extend_eval,atScalar_apply]

theorem diagonal_scaling (t : TorusPoints K n) (x : K) :
    (torus K n).τ t * trans K h x * ((torus K n).τ t)⁻¹ =
      trans K h ((character (letter i - letter j) t : K)*x) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply (points K n K).injective
  rw [map_mul,map_mul,torus_matrix,trans_matrix,trans_matrix]
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  change (Matrix.diagonal (fun k => (value t k).val) * (transvec h x).val) a b =
    ((transvec h ((character (letter i - letter j) t : K)*x)).val * Matrix.diagonal (fun k => (value t k).val)) a b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,transvec_apply,transvec_apply,
    sub_eq_add_neg,character_add,character_neg,character_letter,character_letter,
    Units.val_mul]
  by_cases e : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := e
    rw [ite_eq_right h,ite_eq_left ⟨rfl,rfl⟩,ite_eq_left ⟨rfl,rfl⟩,zero_add,zero_add,
      mul_right_comm _ x, mul_assoc _ ((value t j)⁻¹).val,Units.inv_mul,mul_one]
  rw [ite_eq_right e,ite_eq_right e,add_zero]
  split
  · subst b;rw [one_mul,mul_one]
  rw [zero_mul,mul_zero]

end
end PhaseTwo.Manuscript.Special
