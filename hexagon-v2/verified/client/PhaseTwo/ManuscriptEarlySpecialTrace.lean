import PhaseTwo.ManuscriptEarlySpecialGeneration
import PhaseTwo.ManuscriptLateSpecialTrace

/-! # A conjugation test for entries of matrices in a normal unipotent subgroup -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

def tr (x : Mat n R) : R := x.val.trace

theorem transvec_inv_charTwo [CharP R 2] {i j : I n} (hij : i ≠ j) (z : R) :
    (transvec hij z)⁻¹ = transvec hij z := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  have hsq : Matrix.single i j z * Matrix.single i j z = (0 : Matrix (I n) (I n) R) := by
    rw [single_mul_single, ite_eq_right hij.symm]
  have hm : (transvec hij z * transvec hij z).val =
      (1 : Matrix (I n) (I n) R) + (Matrix.single i j z + Matrix.single i j z) := by
    change ((1 : Matrix (I n) (I n) R) + Matrix.single i j z) *
        ((1 : Matrix (I n) (I n) R) + Matrix.single i j z) = _
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero, add_assoc]
  change (transvec hij z * transvec hij z).val a b = (1 : Matrix (I n) (I n) R) a b
  rw [hm, Matrix.add_apply, Matrix.add_apply, CharTwo.add_self_eq_zero, add_zero]

theorem tr_conj_transvec [CharP R 2] {i j : I n} (hij : i ≠ j) (x : Mat n R) :
    tr (x * (transvec hij 1 * x * (transvec hij 1)⁻¹)) = tr (x ^ 2) + x j i ^ 2 := by
  rw [transvec_inv_charTwo hij 1, tr, tr, pow_two]
  set E : Matrix (I n) (I n) R := Matrix.single i j 1
  have hT : (transvec hij (1 : R)).val = 1 + E := rfl
  have hexp :
      (x * (transvec hij 1 * x * transvec hij 1)).val =
        (x.val * x.val) + (x.val * E * x.val + x.val * x.val * E) +
          (x.val * E * x.val * E) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, hT, add_mul, mul_add, one_mul, mul_one,
      Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have hmid : (x.val * E * x.val).trace + (x.val * x.val * E).trace = 0 := by
    have hcomm : (x.val * E * x.val).trace = (x.val * x.val * E).trace := by
      rw [Matrix.trace_mul_comm (x.val * E) x.val, Matrix.mul_assoc]
    rw [hcomm, CharTwo.add_self_eq_zero]
  rw [hmid, add_zero]
  change (x.val * x.val).trace + (x.val * E * x.val * E).trace =
    (x.val * x.val).trace + x j i ^ 2
  congr 1
  have hsingle (a b : I n) : (x.val * E) a b = if j = b then x a i else 0 := by
    change ∑ k : I n, x.val a k * Matrix.single i j (1 : R) k b = _
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply]
    · intro k _ hki
      simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Matrix.mul_assoc (x.val * E) x.val E]
  change ∑ a : I n, ((x.val * E) * (x.val * E)) a a = x j i ^ 2
  rw [Finset.sum_eq_single j]
  · change ∑ k : I n, (x.val * E) j k * (x.val * E) k j = x j i ^ 2
    rw [Finset.sum_eq_single j]
    · simp [hsingle, pow_two]
    · intro k _ hkj
      simp [hsingle, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ haj
    change ∑ k : I n, (x.val * E) a k * (x.val * E) k a = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hsingle, haj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem unipotent_trace [CharP K 2] {x : Mat n K} (r : ℕ) (h : x ^ (2 ^ r : ℕ) = 1) :
    tr x = tr (1 : Mat n K) := by
  induction r generalizing x with
  | zero => rw [pow_zero,pow_one] at h;rw [h]
  | succ r ih =>
    rw [pow_succ',pow_mul] at h
    have h₁ (a : Mat n K) : tr (a^2) = (tr a)^2 := by
      rw [tr,sq,Matrix.SpecialLinearGroup.coe_mul,ManuscriptLate.Special.trace_square K,sq]
      rfl
    have hz : (tr x + tr (1 : Mat n K))^2 = 0 := by
      rw [CharTwo.add_sq,← h₁,← h₁,ih h,one_pow,CharTwo.add_self_eq_zero]
    rw [← sub_eq_zero,CharTwo.sub_eq_add,eq_zero_of_pow_eq_zero hz]

end
end PhaseTwo.Manuscript.Special
