import PhaseTwo.ManuscriptEarlySpecialSmooth
import PhaseTwo.ManuscriptEarlySpecialConnected
import PhaseTwo.ManuscriptEarlySpecialTrace

/-! # Reductivity of the matrix special linear group in all ranks -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

variable {L : Type} [Field L] [CharP L 2]

omit [CharP L 2] in
theorem diag_pow {x : Mat n L} (hd : ∀ i j, i ≠ j → x i j = 0) (k : ℕ) (i : I n) :
    (x ^ k) i i = x i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ∑ r : I n, (x ^ k) i r * x r i = x i i ^ k * x i i
    rw [Finset.sum_eq_single i]
    · rw [ih]
    · intro r _ hri
      rw [hd r i hri, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

theorem trivial_radical (U : Subgroup (Mat n L)) (hn : U.Normal)
    (hu : ∀ u ∈ U, ∃ r : ℕ, u ^ (2 ^ r : ℕ) = 1) : U = ⊥ := by
  have hz (x : Mat n L) (hx : x ∈ U) : tr x = tr (1 : Mat n L) := by
    obtain ⟨n, h⟩ := hu x hx
    exact unipotent_trace n h
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hoff : ∀ i j, i ≠ j → x i j = 0 := by
    intro i j hij
    have hm := hz _ (U.mul_mem hx (hn.conj_mem x hx (transvec hij.symm 1)))
    rw [tr_conj_transvec hij.symm x, hz _ (U.pow_mem hx 2),add_eq_left] at hm
    exact eq_zero_of_pow_eq_zero hm
  obtain ⟨r, hpow⟩ := hu x hx
  have hdiag : ∀ i : I n, x i i = 1 := by
    intro i
    have hi : x i i ^ (2 ^ r : ℕ) = 1 := by
      have h1 := diag_pow hoff (2 ^ r) i
      rw [hpow] at h1
      exact h1.symm.trans (by simp)
    have h0 : (x i i + 1) ^ (2 ^ r : ℕ) = 0 := by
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

variable (K) [CharP K 2] (n : ℕ) [NeZero n]

theorem functor_reductive : (matrices K n).Reductive where
  smooth := smooth K n
  connected L _ _ _ := connected K n (L := L)
  radical := by
    intro L _ _ _ U hn _ _ hu
    let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
    exact trivial_radical (L := L) U hn hu

theorem reductive : (group K n).Reductive :=
  (coordinates K n).reductive_iff.mp (functor_reductive K n)

end
end PhaseTwo.Manuscript.Special
