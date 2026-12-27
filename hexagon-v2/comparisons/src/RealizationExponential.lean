import RealizationStrings
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Finite exponential series over the target field

The retained library has the elementary nilpotence lemmas. A triangular
summation identity gives the product rule directly over the given field.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open Module.End Finset
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L R : Type} [Field L] [Ring R] [Algebra L R] {X Y : R}

theorem triangularSum (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ range n, ∑ j ∈ range (i+1), f j (i-j) =
      ∑ j ∈ range n, ∑ k ∈ range (n-j), f j k := by
  induction n with
  | zero => rw [sum_range_zero,sum_range_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun j => ∑ k ∈ range (n+1-j), f j k),
      sum_range_succ (fun j => f j (n-j)),← add_assoc,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [Nat.succ_sub (Nat.le_of_lt (mem_range.mp hj)),sum_range_succ]
    rw [Nat.add_sub_cancel_left,Nat.sub_self,sum_range_one]

def series (L : Type) [Field L] [Algebra L R] (X : R) :=
  ∑ i ∈ range (nilpotencyClass X), (i.factorial : L)⁻¹ • X^i

theorem series_eq (L : Type) [Field L] [Algebra L R] {n : ℕ} (h : X^n = 0) :
    series L X = ∑ i ∈ range n, (i.factorial : L)⁻¹ • X^i := by
  apply sum_subset (range_mono (show nilpotencyClass X ≤ n from csInf_le' h))
  intro k _ hk
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (mt mem_range.mpr hk))
    (pow_nilpotencyClass (show IsNilpotent X from ⟨n,h⟩)),smul_zero]

theorem series_zero (L : Type) [Field L] [Algebra L R] : series L (0:R) = 1 := by
  rw [series_eq L (show (0:R)^1 = 0 from pow_one _),sum_range_one,pow_zero,Nat.factorial_zero,
    Nat.cast_one,inv_one,one_smul]


theorem binomialCoeff (L : Type) [Field L] [CharZero L] {i j : ℕ} (h : j ≤ i) :
    (i.factorial : L)⁻¹ * (i.choose j : L) =
      (j.factorial : L)⁻¹ * ((i-j).factorial : L)⁻¹ := by
  have he : (i.choose j : L) * (j.factorial : L) * ((i-j).factorial : L) =
      (i.factorial : L) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h₁ : (j.factorial : L) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h₂ : ((i-j).factorial : L) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i-j)
  have h₃ : (i.factorial : L) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp
  linear_combination he

theorem series_sum (L : Type) [Field L] [CharZero L] [Algebra L R]
    (hc : Commute X Y) (hx : IsNilpotent X) (hy : IsNilpotent Y) :
    series L (X+Y) = series L X * series L Y := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  have ha : (X+Y)^(n+m) = 0 :=
    hc.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hn hm (by omega)
  rw [series_eq L ha]
  let f (j k : ℕ) := ((j.factorial : L)⁻¹ • X^j) * ((k.factorial : L)⁻¹ • Y^k)
  trans ∑ i ∈ range (n+m), ∑ j ∈ range (i+1), f j (i-j)
  · refine sum_congr rfl fun i _ => ?_
    rw [hc.add_pow,smul_sum]
    refine sum_congr rfl fun j hj => ?_
    unfold f
    rw [← nsmul_eq_mul',← Nat.cast_smul_eq_nsmul L,← mul_smul,
      binomialCoeff L (Nat.le_of_lt_succ (mem_range.mp hj)),smul_mul_assoc,mul_smul_comm,mul_smul]
  rw [triangularSum,series_eq L (pow_eq_zero_of_le (Nat.le_add_right n m) hn),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j < n
  · rw [series_eq L (pow_eq_zero_of_le (show m ≤ n+m-j by omega) hm),mul_sum]
  have he : X^j = 0 := pow_eq_zero_of_le (Nat.le_of_not_gt h) hn
  simp only [f,he,smul_zero,zero_mul,sum_const_zero]

def expAt (t : L) (X : R) : R := series L (t • X)

theorem expAt_eq {n : ℕ} (hx : X^n = 0) (t : L) :
    expAt t X = ∑ i ∈ range n, (t^i / (i.factorial : L)) • X^i := by
  have he : (t • X)^n = 0 := by rw [smul_pow,hx,smul_zero]
  rw [expAt,series_eq L he]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_pow,← mul_smul,div_eq_inv_mul]

theorem expAt_zero : expAt (0:L) X = 1 := by rw [expAt,zero_smul,series_zero]

theorem expAt_add [CharZero L] (hx : IsNilpotent X) (t u : L) :
    expAt (t+u) X = expAt t X * expAt u X := by
  rw [expAt,expAt,expAt,add_smul]
  exact series_sum L (((Commute.refl X).smul_left t).smul_right u) (hx.smul t) (hx.smul u)

#print axioms series_sum
#print axioms expAt_add
end PhaseTwo.Manuscript.Forms.Construction
