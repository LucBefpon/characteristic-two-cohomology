import PhaseTwo.MultiplicityLeading
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The integer binomial sequences and their rational polynomials
-/
namespace PhaseTwo.Multiplicity
noncomputable section
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 360000

variable {f g : Sequence} {d : ℕ} {e : ℤ}

def binomialTerm (e : ℤ) (d : ℕ) : Sequence :=
  fun n => e * n.choose d

def binomialPolynomial (e : ℤ) (d : ℕ) : ℚ[X] :=
  C ((e : ℚ) / d.factorial) * descPochhammer ℚ d

theorem binomialTerm_step (e : ℤ) (d n : ℕ) :
    binomialTerm e (d+1) (n+1) - binomialTerm e (d+1) n = binomialTerm e d n := by
  rw [binomialTerm,binomialTerm,binomialTerm,Nat.choose_succ_succ',Nat.cast_add,mul_add,
    add_sub_cancel_right]

theorem binomialTerm_diff (e : ℤ) (d n : ℕ) :
    diff d (binomialTerm e d) n = e := by
  induction d with
  | zero => rw [diff,binomialTerm,Nat.choose_zero_right,Nat.cast_one,mul_one]
  | succ d ih =>
    rw [← diff_derivative,show (fun m => binomialTerm e (d+1) (m+1) -
      binomialTerm e (d+1) m) = binomialTerm e d from funext (binomialTerm_step e d),ih]

theorem binomialPolynomial_eval (e : ℤ) (d n : ℕ) :
    (binomialPolynomial e d).eval (n : ℚ) = (binomialTerm e d n : ℚ) := by
  rw [binomialPolynomial,eval_mul,eval_C,binomialTerm,Int.cast_mul,Int.cast_natCast,
    Nat.cast_choose_eq_descPochhammer_div,div_mul_eq_mul_div,mul_div_assoc]

theorem binomialPolynomial_degree (e : ℤ) (d : ℕ) :
    (binomialPolynomial e d).natDegree ≤ d :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℚ d).le

theorem binomialPolynomial_coeff (e : ℤ) (d : ℕ) :
    (d.factorial : ℚ) * (binomialPolynomial e d).coeff d = e := by
  have hc : (descPochhammer ℚ d).coeff d = 1 := by
    have h := (monic_descPochhammer ℚ d).coeff_natDegree
    rwa [descPochhammer_natDegree] at h
  rw [binomialPolynomial,coeff_C_mul,hc,mul_one,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr d.factorial_ne_zero)]

end
end PhaseTwo.Multiplicity
