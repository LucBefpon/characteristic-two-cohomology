import CharTwo.FamilyDifferential
import Mathlib.Tactic.Ring

/-!
# Twisted Leibniz rule and degree

The transferred operator lowers each Laurent exponent by one, hence
raises the grading of the manuscript by one. This version of the product
rule works before specialization, on the entire extended Rees algebra.
-/
namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)


variable [CharP A 2]

theorem twice_rees (x : Rees K (adic m)) : x+x = 0 := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext i
  change (x.val+x.val).coeff i = 0
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,CharTwo.add_self_eq_zero]

theorem involution_formula (x : Rees K (adic m)) :
    x + t K (adic m) * h.operator K x = h.involution K x := by
  rw [multiply_operator,← add_assoc,twice_rees,zero_add]

theorem operator_product (x y : Rees K (adic m)) :
    h.operator K (x*y) = x*h.operator K y + y*h.operator K x +
      t K (adic m)*h.operator K x*h.operator K y := by
  apply (filtration K (adic m)).parameter_regular
  change t K (adic m) * h.operator K _ = t K (adic m) * _
  rw [multiply_operator,map_mul,← involution_formula,← involution_formula]
  calc
    _ = (x*y+x*y) + t K (adic m) * (x*h.operator K y + y*h.operator K x +
      t K (adic m)*h.operator K x*h.operator K y) := by ring
    _ = _ := by rw [twice_rees,zero_add]

theorem operator_zero_iff (x : Rees K (adic m)) :
    h.operator K x = 0 ↔ h.involution K x = x := by
  constructor
  · intro he
    rw [← involution_formula,he,mul_zero,add_zero]
  · intro he
    apply (filtration K (adic m)).parameter_regular
    change t K (adic m) * h.operator K x = t K (adic m) * 0
    rw [multiply_operator,he,twice_rees,mul_zero]

theorem operator_mon {i : ℤ} {x : A} (hx : x ∈ m ^ (-i).toNat)
    (hy : transfer s x ∈ m ^ (-(i-1)).toNat) :
    h.operator K (mon K (adic m) i x hx) = mon K (adic m) (i-1) (transfer s x) hy := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  ext j
  rw [operator_coeff,mon_val,mon_val,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
  by_cases he : j = i-1
  · rw [he,sub_add_cancel,Finsupp.single_eq_same,Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (by omega : j+1 ≠ i), Finsupp.single_eq_of_ne he,map_zero]

theorem operator_lift {q : ℕ} {x : A} (hx : x ∈ m ^ q) :
    h.operator K (liftTerm K (adic m) q x hx) =
      liftTerm K (adic m) (q+1) (transfer s x) (h.raises hx) := by
  have hx' : x ∈ m ^ (-(-(q : ℤ))).toNat := by simpa only [neg_neg,Int.toNat_natCast]
  have hy : transfer s x ∈ m ^ (-(-(q : ℤ)-1)).toNat := by
    rw [show (-(-(q : ℤ)-1)).toNat = q+1 by omega]
    exact h.raises hx
  exact (h.operator_mon K hx' hy).trans (mon_congr K (adic m) (by omega) rfl)

end
end CharTwo.Symbol.Tangent
