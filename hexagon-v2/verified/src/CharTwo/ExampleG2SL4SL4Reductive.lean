import CharTwo.ExampleG2SL4SL4Connected
import CharTwo.SmoothDomain
import CharTwo.FunctorTheorems
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trivial unipotent radical and reductivity of `SL₄` in characteristic two

In characteristic two, `tr(1) = 4 = 0` and `tr(x²) = tr(x)²`, so every `2`-power
torsion element `x ∈ SL₄(L)` has `tr(x) = 0`. Conjugation by an elementary
transvection `T_{ij}(1)` yields `tr(x * T_{ij}(1) * x * T_{ij}(1)⁻¹) = tr(x²) + x_{ji}²`,
forcing every off-diagonal entry of a normal `2`-power torsion subgroup to vanish.
Every diagonal `2`-power torsion element in characteristic two is `1`.
-/
namespace CharTwo.G2SL4.SL4
noncomputable section
set_option autoImplicit false

section Radical
variable {R L : Type} [CommRing R] [Field L]

def tr (x : Mat R) : R := x.val.trace

theorem tr_eq (x : Mat R) : tr x = x 0 0 + x 1 1 + x 2 2 + x 3 3 :=
  Fin.sum_univ_four _

theorem tr_one [CharP R 2] : tr (1 : Mat R) = 0 := by
  rw [tr_eq]
  change (1 : R) + 1 + 1 + 1 = 0
  rw [CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

theorem tr_square [CharP R 2] (x : Mat R) : tr (x ^ 2) = tr x ^ 2 := by
  have hsum : tr (x ^ 2) = ∑ p : Fin 4 × Fin 4, x p.1 p.2 * x p.2 p.1 := by
    rw [tr, pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Matrix.mul_apply
  rw [hsum]
  have hsplit :
      ∑ p : Fin 4 × Fin 4, x p.1 p.2 * x p.2 p.1 =
        (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2), x p.1 p.2 * x p.2 p.1) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), x p.1 p.2 * x p.2 p.1) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin 4 × Fin 4 => p.1 = p.2) _).symm
  rw [hsplit]
  have hoff :
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), x p.1 p.2 * x p.2 p.1 = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ _
      dsimp only [Prod.swap]
      rw [mul_comm (x j i) (x i j), CharTwo.add_self_eq_zero]
    · rintro ⟨i, j⟩ hp _ heq
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2
      exact absurd (congrArg Prod.fst heq).symm hij
    · rintro ⟨i, j⟩ hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩
    · rintro ⟨i, j⟩ _; rfl
  rw [hoff, add_zero]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2), x p.1 p.2 * x p.2 p.1 =
        ∑ i : Fin 4, x i i ^ 2 := by
    have hbi : Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2) =
        Finset.univ.image (fun i : Fin 4 => (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨k, hk1, hk2⟩ => hk1.symm.trans hk2⟩
    rw [hbi, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
    refine Finset.sum_congr rfl fun i _ => (pow_two _).symm
  rw [hdiag, tr, Matrix.trace]
  change ∑ i : Fin 4, x i i ^ 2 = (∑ i : Fin 4, x i i) ^ 2
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [CharTwo.add_sq]

theorem transvec_inv_charTwo [CharP R 2] {i j : Fin 4} (hij : i ≠ j) (z : R) :
    (transvec hij z)⁻¹ = transvec hij z := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  have hsq : Matrix.single i j z * Matrix.single i j z = (0 : Matrix (Fin 4) (Fin 4) R) := by
    rw [single_mul_single, ite_eq_right hij.symm]
  have hm : (transvec hij z * transvec hij z).val =
      (1 : Matrix (Fin 4) (Fin 4) R) + (Matrix.single i j z + Matrix.single i j z) := by
    change ((1 : Matrix (Fin 4) (Fin 4) R) + Matrix.single i j z) *
        ((1 : Matrix (Fin 4) (Fin 4) R) + Matrix.single i j z) = _
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero, add_assoc]
  change (transvec hij z * transvec hij z).val a b = (1 : Matrix (Fin 4) (Fin 4) R) a b
  rw [hm, Matrix.add_apply, Matrix.add_apply, CharTwo.add_self_eq_zero, add_zero]

theorem tr_conj_transvec [CharP R 2] {i j : Fin 4} (hij : i ≠ j) (x : Mat R) :
    tr (x * (transvec hij 1 * x * (transvec hij 1)⁻¹)) = tr (x ^ 2) + x j i ^ 2 := by
  rw [transvec_inv_charTwo hij 1, tr, tr, pow_two]
  set E : Matrix (Fin 4) (Fin 4) R := Matrix.single i j 1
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
  have hsingle (a b : Fin 4) : (x.val * E) a b = if j = b then x a i else 0 := by
    change ∑ k : Fin 4, x.val a k * Matrix.single i j (1 : R) k b = _
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply]
    · intro k _ hki
      simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Matrix.mul_assoc (x.val * E) x.val E]
  change ∑ a : Fin 4, ((x.val * E) * (x.val * E)) a a = x j i ^ 2
  rw [Finset.sum_eq_single j]
  · change ∑ k : Fin 4, (x.val * E) j k * (x.val * E) k j = x j i ^ 2
    rw [Finset.sum_eq_single j]
    · simp [hsingle, pow_two]
    · intro k _ hkj
      simp [hsingle, hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ haj
    change ∑ k : Fin 4, (x.val * E) a k * (x.val * E) k a = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hsingle, haj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

variable [CharP L 2]

theorem unipotent_trace {x : Mat L} (n : ℕ) (h : x ^ (2 ^ n : ℕ) = 1) : tr x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_one] at h
    rw [h, tr_one]
  | succ n ih =>
    rw [pow_succ', pow_mul] at h
    have hsq : tr x ^ 2 = 0 := tr_square x ▸ ih h
    exact eq_zero_of_pow_eq_zero hsq

omit [CharP L 2] in
theorem diag_pow {x : Mat L} (hd : ∀ i j, i ≠ j → x i j = 0) (k : ℕ) (i : Fin 4) :
    (x ^ k) i i = x i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ∑ r : Fin 4, (x ^ k) i r * x r i = x i i ^ k * x i i
    rw [Finset.sum_eq_single i]
    · rw [ih]
    · intro r _ hri
      rw [hd r i hri, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

theorem trivial_radical (U : Subgroup (Mat L)) (hn : U.Normal)
    (hu : ∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) : U = ⊥ := by
  have hz (x : Mat L) (hx : x ∈ U) : tr x = 0 := by
    obtain ⟨n, h⟩ := hu x hx
    exact unipotent_trace n h
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hoff : ∀ i j, i ≠ j → x i j = 0 := by
    intro i j hij
    have hm := hz _ (U.mul_mem hx (hn.conj_mem x hx (transvec hij.symm 1)))
    rw [tr_conj_transvec hij.symm x, hz _ (U.pow_mem hx 2), zero_add] at hm
    exact eq_zero_of_pow_eq_zero hm
  obtain ⟨n, hpow⟩ := hu x hx
  have hdiag : ∀ i : Fin 4, x i i = 1 := by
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

end Radical

section Reductive
variable (K : Type) [Field K]

theorem noncommutative : ∃ x y : (group K).Point K, x * y ≠ y * x := by
  let f := (points K K).symm
  refine ⟨f (transvec (show (0 : Fin 4) ≠ 1 by decide) 1),
    f (transvec (show (1 : Fin 4) ≠ 0 by decide) 1),
    fun he => noncommuting (R := K) (f.injective ?_)⟩
  rw [map_mul, map_mul, he]

variable [CharP K 2]

theorem functor_reductive : (matrices K).Reductive where
  smooth := smooth K
  connected L _ _ _ := connected K (L := L)
  radical := by
    intro L _ _ _ U hn _ _ hu
    let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    exact trivial_radical (L := L) U hn hu

theorem reductive : (group K).Reductive :=
  (coordinates K).reductive_iff.mp (functor_reductive K)

theorem domain : IsDomain (Coord K) := (reductive K).domain

theorem theoremA : (group K).EvaluationAndSymbols (reductive K).smooth :=
  (coordinates K).theoremA (functor_reductive K)

end Reductive
end
end CharTwo.G2SL4.SL4
