import CharTwo.VertexMatrixConeBase

/-!
# Differential of conjugation as a matrix commutator

Here both arguments can have coefficients in the test algebra. The
derivative of conjugating by a dual-number point is computed directly,
without assuming a characteristic or using smoothness of the group.
-/
namespace CharTwo.AffineGroup
open Symbol.Jets
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S] {G : AffineGroup K A}

namespace DualTest

def constant (K S : Type) [Field K] [CommRing S] [Algebra K S] :
    S →ₐ[K] Trunc S 2 := (cut K 2).comp Polynomial.CAlgHom

theorem origin_constant (s : S) : origin K S (constant K S s) = s := by
  change origin K S (cut K 2 (Polynomial.C s)) = _
  rw [origin_cut,Polynomial.coeff_C_zero]

theorem slope_constant (s : S) : slope K S (constant K S s) = 0 := by
  change slope K S (cut K 2 (Polynomial.C s)) = _
  rw [slope_cut,Polynomial.coeff_C,ite_eq_right one_ne_zero]

theorem origin_constant_matrix (m : Matrix ι ι S) :
    (m.map (constant K S).toLinearMap).map (origin K S) = m :=
  Matrix.ext fun _ _ => origin_constant _

theorem slope_constant_matrix (m : Matrix ι ι S) :
    (m.map (constant K S).toLinearMap).map (slope K S) = 0 :=
  Matrix.ext fun _ _ => slope_constant _

variable [Fintype ι]

theorem slope_product (P Q : Matrix ι ι (Trunc S 2)) :
    (P*Q).map (slope K S) =
      P.map (origin K S) * Q.map (slope K S) + P.map (slope K S) * Q.map (origin K S) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,slope_mul,
    Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem slope_conjugate [DecidableEq ι] (v m : Matrix ι ι S) :
    ((identityPlus v)⁻¹ * m.map (constant K S).toLinearMap * identityPlus v).map (slope K S) =
      m*v - v*m := by
  rw [identityPlus_inv,slope_product,Matrix.map_mul,origin_identityPlus,
    origin_constant_matrix,slope_identityPlus,slope_product,origin_identityPlus,
    slope_constant_matrix,slope_identityPlus,origin_constant_matrix,origin_identityPlus,
    one_mul,mul_zero,zero_add,mul_one,neg_mul,sub_eq_add_neg]

end DualTest

namespace Representation
variable (V : G.Representation M) (b : Module.Basis ι K M) [Fintype ι]

theorem matrix_derivative {v : A →ₗ[K] S} (hv : DerivesAt (1 : G.Point S) v)
    (w : A →ₗ[K] S) :
    V.matrixOf b ((DualTest.slope K S).comp
      (G.adj (DualTest.point hv) ((DualTest.constant K S).toLinearMap.comp w))) =
      V.matrixOf b w * V.matrixOf b v - V.matrixOf b v * V.matrixOf b w := by
  classical
  rw [matrixOf_comp,matrixOf_conjugate,pointMatrix_dual,matrixOf_comp,DualTest.slope_conjugate]

end Representation
end
end CharTwo.AffineGroup
