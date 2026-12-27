import PhaseTwo.ManuscriptEarlySpecialBlock

/-! # The unipotent radical fixes the minor -/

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

variable [IsAlgClosed K] [NeZero n]

theorem minor_upper {u : (group K n).Point K} (hu : u ∈ (flag K n).U) :
    (onN K n).act u (c.minor K) = c.minor K := by
  have hi := inverse_upper K hu
  have he (x y : N K n) : x + y = x - y := by
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (CharTwo.twice K y)]
  rw [minor,he,map_sub,map_mul,map_mul,
    c.block K hu le_rfl c.ab.le,c.block K hu c.ij.le le_rfl,
    c.block K hu le_rfl le_rfl,c.block K hu c.ij.le c.ab.le]
  simp only [upper K hi (le_refl c.i),upper K hi (le_refl c.j),upper K hi c.ij.le,
    upper K hu (le_refl c.a),upper K hu (le_refl c.b),upper K hu c.ab.le,
    Matrix.one_apply,ite_eq_right c.ij.ne',ite_eq_right c.ab.ne',ite_true,
    mul_zero,zero_mul,mul_one,one_mul,one_smul,zero_smul,add_zero,zero_add]
  simp only [Algebra.smul_def,map_mul]
  ring

end Corner

end
end PhaseTwo.Manuscript.Special
