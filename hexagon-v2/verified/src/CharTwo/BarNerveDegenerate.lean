import CharTwo.BarNerveReducedPoints

/-!
# The normalization homotopy on regular functions
The operation on lists is built out of repeating the identity and
subtracting its value from the first slot. The proof computes this
formula directly on test points.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

section List
variable {X : Type} [One X]

def degeneracy : List X → (List X → R) →ₗ[R] R
  | [] => 0
  | x :: l => {
    toFun F := degeneracy l (fixing x F - fixing 1 F) + F (1 :: 1 :: l)
    map_add' F H := by
      change degeneracy l ((fixing x F + fixing x H) - (fixing 1 F + fixing 1 H)) +
        (F (1 :: 1 :: l) + H (1 :: 1 :: l)) = _
      rw [add_sub_add_comm, map_add, add_add_add_comm]
    map_smul' c F := by
      change degeneracy l (c • fixing x F - c • fixing 1 F) + c • F (1::1::l) = c • _
      rw [← smul_sub, map_smul, smul_add] }

theorem degeneracy_cons (x : X) (l : List X) (F : List X → R) :
    degeneracy (x::l) F = degeneracy l (fixing x F - fixing 1 F) + F (1::1::l) := by
  rw [degeneracy]
  rfl

end List

open Cochain
variable [Module.Finite K A]

theorem reduced_fixing (x : G.Point R) (f : Cochain K G.Dual) :
    fixing x (observe R f) - fixing 1 (observe R f) =
      ∑ i, x.eval (bvec K A i) • observe R (shift (reducedFunctional G i).val f) := by
  funext l
  change value (x::l) f - value (1::l) f = _
  rw [Finset.sum_apply, value_one_cons, value_cons]
  change _ = ∑ i, x.eval (bvec K A i) * value l (shift (reducedFunctional G i).val f)
  have h : ∑ i, x.eval (bvec K A i) *
      value l (Dual.augmentation G (functional G i) • shift 1 f) = value l (shift 1 f) := by
    simp only [map_smul]
    simp only [Algebra.smul_def, ← mul_assoc, ← Finset.sum_mul,
      Dual.augmentation_apply, ← point_expand, map_one, one_mul]
  rw [sub_eq_iff_eq_add, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← map_add, reducedFunctional, ← split_shift]

theorem value_degeneracy (f : Cochain K G.Dual) (l : List (G.Point R)) :
    value l (hom (Dual.augmentation G) f) = degeneracy l (observe R f) := by
  induction l generalizing f with
  | nil => rw [value_nil, hom_nil, map_zero]; rfl
  | cons x l ih =>
    rw [value_cons, degeneracy_cons, reduced_fixing, map_sum]
    simp only [shift_hom, map_add, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih _)
    · change _ = value (1::1::l) f
      rw [value_one_cons, value_one_cons]
      simp only [Algebra.smul_def, ← mul_assoc, ← Finset.sum_mul, Dual.augmentation_apply,
        ← point_expand, map_one, one_mul]

theorem regularHom_eval (f : Regular G) (l : List (G.Point R)) :
    (regularHom G f).eval l = degeneracy l f.eval := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  rw [regularHom_functions, eval_functions]
  exact value_degeneracy f l


end
end CharTwo.Bar.Nerve
