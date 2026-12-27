import PhaseTwo.ManuscriptEarlySpecialMinor

/-! # The lower simple-root parameter and its linear coefficient -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

namespace Corner
variable (K) [CharP K 2] (c : Corner n)

variable [NeZero n]

theorem left_column {r : I n} (hr : c.b < r) (t : K) :
    (onN K n).act (trans K c.ab.ne' t) (z K n r c.a) =
      z K n r c.a + t • z K n r c.b := by
  rw [z_act,map_inv,trans_matrix,transvec_inv_charTwo,Finset.sum_comm]
  simp only [transvec_apply,hr.ne,false_and,ite_false,add_zero,and_true,ite_mul,
    zero_mul,one_mul,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,one_smul]

theorem lowering (t : K) :
    (onN K n).act (trans K c.ab.ne' t) (c.fromLeft K) =
      c.fromLeft K + t • c.minor K + t^2 • c.fromRight K := by
  rw [fromLeft,map_mul,c.left_column K c.bi,c.left_column K c.bj,minor,fromRight]
  simp only [Algebra.smul_def,map_pow]
  ring

end Corner

end
end PhaseTwo.Manuscript.Special
