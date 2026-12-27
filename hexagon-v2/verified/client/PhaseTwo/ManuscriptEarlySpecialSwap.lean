import PhaseTwo.ManuscriptEarlySpecialStair
import PhaseTwo.ManuscriptEarlySpecialSquare

/-! # The outer permutation and the square-zero representative are conjugate -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open scoped Matrix
variable (K) [CharP K 2] {σ : Equiv.Perm (I n)}

def shear {s : ℕ} (h : 2*s ≤ n+1) : Mat n K :=
  asInvolution (Y := (stair K n s)ᵀ) (by rw [← Matrix.transpose_mul,stair_square h,Matrix.transpose_zero])

theorem shear_entry {s : ℕ} (h : 2*s ≤ n+1) (i j : I n) :
    shear K h i j = (if i = j then 1 else 0) + if i.val < s ∧ j = i.rev then 1 else 0 := by
  change (1 + (stair K n s)ᵀ) i j = _
  rw [Matrix.add_apply,Matrix.one_apply,Matrix.transpose_apply,stair_entry]

theorem permute_col (M : Mat n K) (hs : Ordered σ) (i j : I n) :
    (M * permMat K σ) i j = M i (σ j) := by
  rw [mul_apply,Finset.sum_eq_single (σ j)]
  · rw [permMat_apply,hs.involutive,ite_eq_left rfl,mul_one]
  · intro k _ hk
    have he : j ≠ σ k := fun he => hk (by rw [he,hs.involutive])
    rw [permMat_apply,ite_eq_right he,mul_zero]
  · simp

theorem swap_identity (hs : Ordered σ) :
    shear K hs.bound * permMat K σ =
      asInvolution (stair_square hs.bound) * shear K hs.bound := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [permute_col K _ hs]
  change _ = ((1 + stair K n (pairs σ)) * (shear K hs.bound).val) i j
  rw [add_mul,one_mul,Matrix.add_apply,stair_row,shear_entry,shear_entry,shear_entry]
  have hi : i = σ j ↔ σ i = j := by rw [← σ.injective.eq_iff (a := i),hs.involutive]
  rcases lt_trichotomy i (σ i) with h|h|h
  · have hl := (hs.left_iff i).mp h
    have hh := not_lt.mpr (rev_out hs.bound hl)
    have h' := hs.rev h.ne'
    have hj : σ j = i.rev ↔ i = j := by rw [← h',σ.injective.eq_iff,eq_comm]
    simp only [hi,hj,h',hl,hh,ite_false,true_and,add_zero,eq_comm (a := j) (b := i.rev)]
    rw [add_comm]
  · have hf := (hs.fixed_iff i).mp h.symm
    simp only [hi,h.symm,not_lt.mpr hf.1,not_lt.mpr hf.2,false_and,ite_false,add_zero]
  have hh := (hs.right_iff i).mp h
  have hl := not_lt.mpr (rev_out hs.bound hh)
  rw [Fin.rev_rev] at hl
  have h' := hs.rev h.ne
  simp only [hi,h',hl,hh,false_and,true_and,ite_true,ite_false,add_zero,Fin.rev_rev]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,add_left_comm,CharTwo.twice K,add_zero]
  rw [ite_eq_right hij,ite_eq_right (Ne.symm hij),zero_add,add_zero]

end
end PhaseTwo.Manuscript.Special
