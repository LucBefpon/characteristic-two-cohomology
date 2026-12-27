import PhaseTwo.ManuscriptLatePfExpand

/-! # Proposition 12.1, Pfaffian straightening without a characteristic restriction on rank

Keep track of the fixed letters of the two columns. Moving one
through the Pfaffian either removes two fixed letters, contributes
one vector coefficient, or moves the row into the determinant.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable [CharP R 2]

theorem shuffle_fixed {A B D : Col n} {z : R} (h : Alternating P) (b c : Bool) (j k : ℕ)
    (hu : m < U.card)
    (hz : Target P v M m (U.card + D.card + A.card + B.card)
      (mass U + mass D + mass A + mass B) z) :
    z * (rows P D * (slice j (cut A (bundle P v b)) *
      slice k (cut B (bundle P v c)))).atSet U ∈ M := by
  rcases A.eq_empty_or_nonempty with ha|⟨i,hi⟩
  · subst A
    rcases B.eq_empty_or_nonempty with hb|hb
    · subst B
      rw [cut_empty,cut_empty]
      exact absorb_slices h b c j k hu (by
        simpa [show mass (∅ : Col n) = 0 by simp [mass]] using hz)
    rw [mul_comm (slice _ _)]
    exact shuffle_fixed (A := B) (B := ∅) (D := D) h c b k j hu (by convert hz using 1 <;> omega)
  have hm := mass_erase hi
  have hc := card_erase_of_mem hi
  have hh := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  rw [← insert_erase hi,cut_insert (notMem_erase _ _),fixed h,slice_add,slice_add,
    slice_sum,slice_C,add_mul,add_mul,sum_mul,mul_add,mul_add,mul_sum,plus,plus,Grass.sum,
    mul_add,mul_add,mul_sum]
  refine M.add_mem (M.add_mem ?_ (M.sum_mem fun l hl => ?_)) ?_
  · rw [mul_assoc (C _),mul_left_comm _ (C _),C_mul,← mul_assoc]
    exact shuffle_fixed (A := A.erase i) (B := B) (D := D) h false c j k hu (hz.linear h b i (by omega) (by omega))
  · rw [slice_C,mul_assoc (C _),mul_left_comm _ (C _),C_mul,← mul_assoc]
    have hm' := mass_erase hl
    have hc' := card_erase_of_mem hl
    have hh' := card_pos.mpr (show (A.erase i).Nonempty from ⟨l,hl⟩)
    exact shuffle_fixed (A := (A.erase i).erase l) (B := B) (D := D) h b c j k hu (hz.quad h i l (by omega) (by omega))
  cases j with
  | zero =>
    rw [slice_line_zero,zero_mul,mul_zero,Grass.zero,mul_zero]
    exact M.zero_mem
  | succ j =>
    rw [slice_line,mul_assoc (line _),← mul_assoc,mul_comm _ (line _)]
    by_cases hd : i ∈ D
    · have he : rows P D = line (P i) * rows P (D.erase i) := (mul_prod_erase _ _ hd).symm
      rw [he,← mul_assoc (line _) (line _),line_square,zero_mul,zero_mul,Grass.zero,mul_zero]
      exact M.zero_mem
    rw [← rows_insert P D hd]
    exact shuffle_fixed (A := A.erase i) (B := B) (D := insert i D) h b c j k hu (by
      rw [card_insert_of_notMem hd,mass_insert hd]
      convert hz using 1 <;> omega)
termination_by (A.card+B.card,B.card)
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := card_pos.mpr hb; omega

end
end PhaseTwo.ManuscriptLate.Pf
