import CharTwo.FamilyGeneration
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Restriction to the punctured parameter line

The ambient Laurent polynomial algebra itself satisfies the universal
property of localization at the parameter. Its structure map is the
given inclusion of finite Laurent series.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]

open AddMonoidAlgebra

theorem parameter_unit : IsUnit (t K W).val := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨single (-1) 1,?_⟩
  change single 1 1 * single (-1) 1 = (1 : AddMonoidAlgebra R ℤ)
  rw [single_mul_single,mul_one,add_neg_cancel,← one_def]

theorem clear_denominator (x : AddMonoidAlgebra R ℤ) :
    ∃ (n : ℕ) (a : Rees K W), x * (t K W).val ^ n = a.val := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,zero_mul _⟩
  | add x y hx hy =>
    obtain ⟨m,a,ha⟩ := hx
    obtain ⟨n,b,hb⟩ := hy
    refine ⟨m+n,a*t K W ^ n + b*t K W ^ m,?_⟩
    change (x+y)*_ = a.val*(t K W).val^n + b.val*(t K W).val^m
    rw [add_mul,pow_add,← mul_assoc,ha,mul_comm ((t K W).val^m),← mul_assoc,hb]
  | single i a =>
    let n := (-i).toNat
    have hn : a ∈ W (-(i+(n:ℤ))).toNat := by
      rw [show (-(i+(n:ℤ))).toNat = 0 by dsimp only [n]; omega]
      exact mem_zero W _
    refine ⟨n,mon K W (i+n) a hn,?_⟩
    change single i a * single 1 (1 : R) ^ n = single (i+(n : ℤ)) a
    rw [single_pow,one_pow,single_mul_single,mul_one,nsmul_eq_mul,mul_one]

theorem away : IsLocalization.Away (t K W) (LaurentPolynomial R) := by
  apply IsLocalization.Away.mk
  · exact parameter_unit K W
  · exact clear_denominator K W
  · intro x y he
    exact ⟨0,congrArg (fun a => (t K W)^0 * a) (Subtype.ext he)⟩

end
end CharTwo.Family
