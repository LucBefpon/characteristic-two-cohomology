import PhaseTwo.ManuscriptEarlySpecialCut
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Square-zero matrices representing every rank stratum -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

def stair (K : Type) [Field K] (n s : ℕ) : MatrixN n K :=
  Matrix.of fun i j => if j.val < s ∧ i = j.rev then 1 else 0

theorem stair_entry (s : ℕ) (i j : I n) :
    stair K n s i j = if j.val < s ∧ i = j.rev then 1 else 0 := rfl

theorem rev_out {s : ℕ} (h : 2*s ≤ n+1) {i : I n} (hi : i.val < s) :
    s ≤ i.rev.val := by rw [Fin.val_rev];omega

theorem stair_col (s : ℕ) (M : MatrixN n K) (i j : I n) :
    (M * stair K n s) i j = if j.val < s then M i j.rev else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j.val < s <;> simp [stair_entry,h]

theorem stair_row (s : ℕ) (M : MatrixN n K) (i j : I n) :
    (stair K n s * M) i j = if i.rev.val < s then M i.rev j else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i.rev]
  · simp [stair_entry]
  · intro k _ hk
    have hn : i ≠ k.rev := fun he => hk (by rw [he,Fin.rev_rev])
    simp [stair_entry,hn]
  · simp

theorem stair_square {s : ℕ} (h : 2*s ≤ n+1) : stair K n s * stair K n s = 0 := by
  ext i j
  rw [stair_col]
  split
  · rename_i hj
    simp only [stair_entry,not_lt.mpr (rev_out h hj),false_and,ite_false,Matrix.zero_apply]
  rfl

theorem initial_card {s : ℕ} (h : s ≤ n+1) : (initial n s).card = s := by
  by_cases hs : s = n+1
  · have he : initial n s = Finset.univ :=
      Finset.eq_univ_of_forall (fun i => mem_initial.mpr (hs ▸ i.isLt))
    rw [he,Finset.card_univ,Fintype.card_fin,hs]
  let i : I n := ⟨s,by omega⟩
  have he : initial n s = Finset.Iio i := by
    ext j
    rw [mem_initial,Finset.mem_Iio]
    rfl
  rw [he,Fin.card_Iio]

theorem stair_rank {s : ℕ} (h : 2*s ≤ n+1) : (stair K n s).rank = s := by
  let J := initial n s
  let M := stair K n s
  have hj : J.card = s := initial_card (by omega)
  refine le_antisymm ?_ ?_
  · rw [← Matrix.rank_transpose]
    refine (Matrix.rank_le_card_of_support_subset _ J ?_).trans hj.le
    rw [Function.support_subset_iff']
    intro j hj'
    have hjs : ¬ j.val < s := fun h' => hj' (mem_initial.mpr h')
    funext i
    exact ite_eq_right (fun hp : j.val < s ∧ i = j.rev => hjs hp.1)
  have he : M.submatrix (fun i : J => i.val.rev) (fun j : J => j.val) = 1 := by
    ext i j
    simp only [M,Matrix.submatrix_apply,stair_entry,mem_initial.mp j.property,true_and,
      Fin.rev_inj,Subtype.val_inj,Matrix.one_apply]
  have hh := M.rank_submatrix_le (fun i : J => i.val.rev) (fun j : J => j.val)
  rw [he,Matrix.rank_one,Fintype.card_coe,hj] at hh
  exact hh

end
end PhaseTwo.Manuscript.Special
