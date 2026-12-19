import CharTwo.ExampleSL3Coordinates
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# No normal unipotent subgroup in SL₃ in characteristic two

In characteristic two, `tr(1) = 1 + 1 + 1 = 1` and `tr(x²) = tr(x)²`, so every
element `x ∈ SL₃(L)` of 2-power order has `tr(x) = 1`. Multiplying `x` by its
conjugate under an elementary transvection `T_{ij}(1)` yields
`tr(x * T_{ij}(1) * x * T_{ij}(1)⁻¹) = tr(x²) + x_{ji}²`, forcing every
off-diagonal entry of a normal 2-power torsion subgroup to vanish. Every
diagonal 2-power torsion element in characteristic two is the identity.
-/
namespace CharTwo.SL3
noncomputable section
set_option autoImplicit false
variable {R L : Type} [CommRing R] [Field L]

def tr (x : Mat R) : R := x.val.trace

theorem tr_eq (x : Mat R) : tr x = x 0 0 + x 1 1 + x 2 2 :=
  Fin.sum_univ_three _

theorem tr_one [CharP R 2] : tr (1 : Mat R) = 1 := by
  rw [tr_eq]
  change (1 : R) + 1 + 1 = 1
  rw [CharTwo.add_self_eq_zero, zero_add]

theorem tr_square [CharP R 2] (x : Mat R) : tr (x ^ 2) = tr x ^ 2 := by
  rw [pow_two, tr_eq, tr_eq, mul_apply, mul_apply, mul_apply]
  have h :
      (x 0 0 * x 0 0 + x 0 1 * x 1 0 + x 0 2 * x 2 0) +
      (x 1 0 * x 0 1 + x 1 1 * x 1 1 + x 1 2 * x 2 1) +
      (x 2 0 * x 0 2 + x 2 1 * x 1 2 + x 2 2 * x 2 2) =
      (x 0 0 + x 1 1 + x 2 2) ^ 2 +
      ((x 0 1 * x 1 0 + x 0 2 * x 2 0 + x 1 2 * x 2 1 -
        (x 0 0 * x 1 1 + x 0 0 * x 2 2 + x 1 1 * x 2 2)) +
       (x 0 1 * x 1 0 + x 0 2 * x 2 0 + x 1 2 * x 2 1 -
        (x 0 0 * x 1 1 + x 0 0 * x 2 2 + x 1 1 * x 2 2))) := by ring
  rw [h, CharTwo.add_self_eq_zero, add_zero]

theorem transvec_inv_charTwo [CharP R 2] {i j : Fin 3} (hij : i ≠ j) (z : R) :
    (transvec hij z)⁻¹ = transvec hij z := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  have hsq : Matrix.single i j z * Matrix.single i j z = (0 : Matrix (Fin 3) (Fin 3) R) := by
    ext u v
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hij.symm
    all_goals simp
  have hm : (transvec hij z * transvec hij z).val =
      (1 : Matrix (Fin 3) (Fin 3) R) + (Matrix.single i j z + Matrix.single i j z) := by
    change ((1 : Matrix (Fin 3) (Fin 3) R) + Matrix.single i j z) *
        ((1 : Matrix (Fin 3) (Fin 3) R) + Matrix.single i j z) = _
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero, add_assoc]
  change (transvec hij z * transvec hij z).val a b = (1 : Matrix (Fin 3) (Fin 3) R) a b
  rw [hm, Matrix.add_apply, Matrix.add_apply, CharTwo.add_self_eq_zero, add_zero]

theorem tr_conj_transvec [CharP R 2] {i j : Fin 3} (hij : i ≠ j) (x : Mat R) :
    tr (x * (transvec hij 1 * x * (transvec hij 1)⁻¹)) = tr (x ^ 2) + x j i ^ 2 := by
  rw [transvec_inv_charTwo hij 1, tr, tr, pow_two]
  set E : Matrix (Fin 3) (Fin 3) R := Matrix.single i j 1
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
  have hsingle (a b : Fin 3) : (x.val * E) a b = if j = b then x a i else 0 := by
    change ∑ k : Fin 3, x.val a k * Matrix.single i j (1 : R) k b = _
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply]
    · intro k _ hki
      simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Matrix.mul_assoc (x.val * E) x.val E]
  change ∑ a : Fin 3, ((x.val * E) * (x.val * E)) a a = x j i ^ 2
  rw [Finset.sum_eq_single j]
  · change ∑ k : Fin 3, (x.val * E) j k * (x.val * E) k j = x j i ^ 2
    rw [Finset.sum_eq_single j]
    · simp [hsingle, pow_two]
    · intro k _ hkj
      simp [hsingle, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ haj
    change ∑ k : Fin 3, (x.val * E) a k * (x.val * E) k a = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hsingle, haj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

variable [CharP L 2]

theorem unipotent_trace {x : Mat L} (n : ℕ) (h : x ^ (2 ^ n : ℕ) = 1) : tr x = 1 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at h
    rw [h, tr_one]
  | succ n ih =>
    rw [pow_succ', pow_mul] at h
    have hsq : tr x ^ 2 = 1 := tr_square x ▸ ih h
    have h0 : (tr x + 1) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hsq, one_pow, CharTwo.add_self_eq_zero]
    have h1 : tr x + 1 = 0 := eq_zero_of_pow_eq_zero h0
    simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h1)

theorem diag_pow {x : Mat L} (hd : ∀ i j, i ≠ j → x i j = 0) (k : ℕ) (i : Fin 3) :
    (x ^ k) i i = x i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, mul_apply]
    fin_cases i <;>
      simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 1 0 (by decide), hd 1 2 (by decide),
        hd 2 0 (by decide), hd 2 1 (by decide)] <;>
      exact Or.inl (by simpa using ih)

theorem trivial_radical (U : Subgroup (Mat L)) (hn : U.Normal)
    (hu : ∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) : U = ⊥ := by
  have hz (x : Mat L) (hx : x ∈ U) : tr x = 1 := by
    obtain ⟨n, h⟩ := hu x hx
    exact unipotent_trace n h
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hoff : ∀ i j, i ≠ j → x i j = 0 := by
    intro i j hij
    have hm := hz _ (U.mul_mem hx (hn.conj_mem x hx (transvec hij.symm 1)))
    rw [tr_conj_transvec hij.symm x, hz _ (U.pow_mem hx 2)] at hm
    have hsq : x i j ^ 2 = 0 := add_left_cancel (hm.trans (add_zero (1 : L)).symm)
    exact eq_zero_of_pow_eq_zero hsq
  obtain ⟨n, hpow⟩ := hu x hx
  have hdiag : ∀ i : Fin 3, x i i = 1 := by
    intro i
    have hi : x i i ^ (2 ^ n : ℕ) = 1 := by
      have h1 := diag_pow hoff (2 ^ n) i
      rw [hpow] at h1
      exact h1.symm.trans (by simp)
    have h0 : (x i i + 1) ^ (2 ^ n : ℕ) = 0 := by
      rw [add_pow_char_pow (R := L) (p := 2), hi, one_pow, CharTwo.add_self_eq_zero]
    have h1 : x i i + 1 = 0 := eq_zero_of_pow_eq_zero h0
    simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h1)
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  by_cases h : i = j
  · subst h
    rw [hdiag i]
    simp
  · rw [hoff i j h]
    simp [h]

end
end CharTwo.SL3
