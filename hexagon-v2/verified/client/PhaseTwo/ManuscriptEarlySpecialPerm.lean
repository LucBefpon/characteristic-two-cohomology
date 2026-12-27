import PhaseTwo.ManuscriptEarlySpecialTorus

/-! # Permutation matrices in characteristic two -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

variable (K) [CharP K 2]

private theorem zunits_smul_charTwo (u : ℤˣ) (x : K) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul ℤˣ x
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, CharTwo.neg_eq]

def permMat (σ : Equiv.Perm (I n)) : Mat n K :=
  .mk (Matrix.of fun i j => if j = σ i then (1 : K) else 0) (by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single σ⁻¹]
    · rw [zunits_smul_charTwo]
      refine Finset.prod_eq_one fun i _ => ?_
      simp
    · intro τ _ hτ
      have hex : ∃ i : I n, i ≠ σ (τ i) := by
        by_contra h
        push Not at h
        apply hτ
        exact Equiv.Perm.ext fun i => σ.injective ((h i).symm.trans (σ.apply_symm_apply i).symm)
      obtain ⟨i, hi⟩ := hex
      have hp0 : ∏ j : I n, (if j = σ (τ j) then (1 : K) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      change Equiv.Perm.sign τ • (∏ j : I n, (if j = σ (τ j) then (1 : K) else 0)) = 0
      rw [hp0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h)

theorem permMat_apply (σ : Equiv.Perm (I n)) (i j : I n) :
    permMat K σ i j = if j = σ i then 1 else 0 := rfl

theorem permMat_inv (σ : Equiv.Perm (I n)) : (permMat K σ)⁻¹ = permMat K σ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ∑ k : I n, permMat K σ i k * permMat K σ⁻¹ k j = (1 : Matrix (I n) (I n) K) i j
  rw [Finset.sum_eq_single (σ i)]
  · simp [permMat_apply, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [permMat_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

def permPt (σ : Equiv.Perm (I n)) : (group K n).Point K :=
  (points K n K).symm (permMat K σ)

theorem permPt_conj_diag (σ : Equiv.Perm (I n)) (t : TorusPoints K n) (i j : I n) :
    points K n K ((permPt K σ)⁻¹ * (torus K n).τ t * permPt K σ) i j =
      diagonal t (σ⁻¹ i) (σ⁻¹ j) := by
  rw [map_mul, map_mul, map_inv, permPt, MulEquiv.apply_symm_apply, permMat_inv]
  change ∑ r : I n, (∑ k : I n, permMat K σ⁻¹ i k * points K n K ((torus K n).τ t) k r) *
      permMat K σ r j = _
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · rw [Finset.sum_eq_single (σ⁻¹ i)]
    · have hσj : j = σ (σ⁻¹ j) := (σ.apply_symm_apply j).symm
      rw [permMat_apply, permMat_apply, ite_eq_left rfl,
        ite_eq_left hσj, one_mul, mul_one, torus_matrix]
    · intro k _ hk; rw [permMat_apply, ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    have hne : j ≠ σ r := fun h => hr (by rw [h]; exact (σ.symm_apply_apply r).symm)
    rw [permMat_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end
end PhaseTwo.Manuscript.Special
