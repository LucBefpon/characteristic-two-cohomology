import PhaseTwo.ManuscriptEarlySpecialRankCorner

/-! # Principal-block determinants on triangular double cells -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable {r : ℕ} {q : Prefix n r → I n}

theorem sum_block (hq : Function.Injective q) (f : I n → K)
    (hf : ∀ k, k ∉ Set.range q → f k = 0) :
    ∑ k, f k = ∑ i, f (q i) := by
  rw [← Finset.sum_image (f := f) (s := Finset.univ) hq.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hf k ?_)).symm
  rintro ⟨i,rfl⟩
  exact hk (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem block_det (hq : Function.Injective q) (A B : MatrixN n K)
    (d : I n → K) (ha : ∀ i k, k ∉ Set.range q → A (q i) k = 0)
    (hb : ∀ i k, k ∉ Set.range q → B k (q i) = 0)
    (hla : ∀ i j, i ≤ j → A (q i) (q j) = (1 : MatrixN n K) (q i) (q j))
    (hlb : ∀ i j, j ≤ i → B (q i) (q j) = (1 : MatrixN n K) (q i) (q j)) :
    ((A * Matrix.diagonal d * B).submatrix q q).det = ∏ i, d (q i) := by
  have he : (A * Matrix.diagonal d * B).submatrix q q =
      A.submatrix q q * Matrix.diagonal (fun i => d (q i)) * B.submatrix q q := by
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.diagonal_apply,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    refine sum_block hq _ (fun k hk => ?_)
    simp only [ha i k hk,hb j k hk,mul_zero]
  have h1 : (A.submatrix q q).IsLowerTriangular := by
    intro i j h
    change i < j at h
    rw [Matrix.submatrix_apply,hla _ _ h.le,Matrix.one_apply_ne (hq.ne h.ne)]
  have h2 : (B.submatrix q q).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [Matrix.submatrix_apply,hlb _ _ h.le,Matrix.one_apply_ne (hq.ne h.ne')]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_of_isLowerTriangular _ h1,
    Matrix.det_of_isUpperTriangular h2,Matrix.det_diagonal]
  simp [hla,hlb]

theorem back_injective : Function.Injective (back n r) :=
  fun _ _ h => Subtype.ext (Fin.rev_inj.mp h)

theorem back_out (i : Prefix n r) {k : I n} (hk : k ∉ Set.range (back n r)) :
    k < back n r i := by
  have hh : r ≤ k.rev.val := le_of_not_gt fun h =>
    hk ⟨⟨k.rev,mem_initial.mpr h⟩,Fin.rev_rev _⟩
  have hi := mem_initial.mp i.property
  change k.val < i.val.rev.val
  rw [Fin.val_rev]
  rw [Fin.val_rev] at hh
  omega

theorem front_out (i : Prefix n r) {k : I n} (hk : k ∉ Set.range (front n r)) :
    front n r i < k := by
  have hh : r ≤ k.val := le_of_not_gt fun h => hk ⟨⟨k,mem_initial.mpr h⟩,rfl⟩
  exact (mem_initial.mp i.property).trans_le hh

end
end PhaseTwo.Manuscript.Special
