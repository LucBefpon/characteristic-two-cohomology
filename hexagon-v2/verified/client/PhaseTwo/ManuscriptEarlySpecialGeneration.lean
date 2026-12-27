import PhaseTwo.ManuscriptEarlySpecialCoordinates

/-! # Generation by elementary transvections -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

variable {L : Type} [Field L]

theorem single_mul_single {R : Type} [CommRing R] {i j k l : I n} (a b : R) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else (0 : Matrix (I n) (I n) R) := by
  ext u v
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply]
      split_ifs <;> simp_all
    · intro r _ hrj
      simp [hrj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hjk
    all_goals simp

private def weylElem {i j : I n} (h : i ≠ j) (c : L) : Mat n L :=
  transvec h c * transvec h.symm (-c⁻¹) * transvec h c

private theorem weylElem_val {i j : I n} (h : i ≠ j) {c : L} (hc : c ≠ 0) :
    (weylElem h c).val =
      (1 : Matrix (I n) (I n) L) - Matrix.single i i 1 - Matrix.single j j 1 +
        Matrix.single i j c + Matrix.single j i (-c⁻¹) := by
  have ht (u v : I n) (huv : u ≠ v) (z : L) :
      (transvec huv z).val = (1 : Matrix (I n) (I n) L) + Matrix.single u v z := rfl
  simp only [weylElem, Matrix.SpecialLinearGroup.coe_mul, ht, add_mul, mul_add, one_mul, mul_one,
    single_mul_single, ite_true, h.symm, ite_false, add_zero]
  have h1 : c * -c⁻¹ = -1 := by field_simp [hc]
  have h2 : -c⁻¹ * c = -1 := by field_simp [hc]
  have h3 : -1 * c = -c := by ring
  rw [h1, h2, h3]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> ring

private def diagPair (i j : I n) (h : i ≠ j) (u : L) : Mat n L :=
  weylElem h u * weylElem h (-1)

private theorem diagPair_apply {i j : I n} (h : i ≠ j) {u : L} (hu : u ≠ 0) (a b : I n) :
    diagPair i j h u a b =
      if a = b then (if a = i then u else if a = j then u⁻¹ else 1) else 0 := by
  have hval : (diagPair i j h u).val = (weylElem h u).val * (weylElem h (-1)).val := rfl
  change (diagPair i j h u).val a b = _
  rw [hval, weylElem_val h hu, weylElem_val h (neg_ne_zero.mpr one_ne_zero)]
  have hinv : -(-1 : L)⁻¹ = 1 := by simp
  rw [hinv]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    single_mul_single, ite_true, h, h.symm, ite_false, add_zero, sub_zero]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi; simp [h.symm]
    · by_cases hbj : b = j
      · subst hbj; simp [h, h.symm]
      · simp [Ne.symm hbi, Ne.symm hbj]
  · by_cases haj : a = j
    · subst haj
      by_cases hbj : b = a
      · subst hbj; simp [h, h.symm]
      · by_cases hbi : b = i
        · subst hbi; simp [h, h.symm]
        · simp [Ne.symm hbi, Ne.symm hbj]
    · by_cases hab : a = b
      · subst hab; simp [hai, haj, Ne.symm hai, Ne.symm haj]
      · simp [hab, Ne.symm hai, Ne.symm haj]

theorem transvection_induction [NeZero n] {p : Mat n L → Prop}
    (htransvec : ∀ (i j : I n) (hij : i ≠ j) (c : L), p (transvec hij c))
    (hmul : ∀ x y, p x → p y → p (x * y)) (x : Mat n L) : p x := by
  apply Matrix.SpecialLinearGroup.diagonal_transvection_induction' p x _ htransvec hmul
  intro i j hij c hc
  have h : Matrix.SpecialLinearGroup.diag2n hij c hc = diagPair i j hij c := by
    apply Matrix.SpecialLinearGroup.ext
    intro a b
    rw [diagPair_apply hij hc]
    change Matrix.diagonal _ a b = _
    rw [Matrix.diagonal_apply]
  rw [h]
  have hw (z : L) : p (weylElem hij z) :=
    hmul _ _ (hmul _ _ (htransvec _ _ _ _) (htransvec _ _ _ _)) (htransvec _ _ _ _)
  exact hmul _ _ (hw _) (hw _)

end
end PhaseTwo.Manuscript.Special
