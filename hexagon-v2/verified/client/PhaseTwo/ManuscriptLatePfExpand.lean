import PhaseTwo.ManuscriptLatePfTarget

/-! # Proposition 12.1, absorbing row factors into a larger Pfaffian -/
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

theorem rows_slice (P : Mat n R) (D U : Col n) (j : ℕ) (X : Grass (Letter n) R) :
    (rows P D * slice j X).atSet U =
      if D.card+j = U.card then (rows P D * X).atSet U else 0 := by
  rw [product,product,ite_sum_zero]
  refine sum_congr rfl fun I hi => ?_
  by_cases he : D.card = I.card
  · have hk := card_sdiff_add_card_eq_card (mem_powerset.mp hi)
    rw [slice_apply]
    split_ifs <;> first | rfl | omega | exact mul_zero _
  have hz : (rows P D).atSet I = 0 := minor_wrong P D I he
  rw [hz,zero_mul,zero_mul,ite_self]

variable [CharP R 2]

theorem absorb (h : Alternating P) (b : Bool)
    (hu : m < U.card)
    (hz : Target P v M m (U.card + D.card + A.card) (mass U + mass D + mass A) z) :
    z * (rows P D * cut A (bundle P v b)).atSet U ∈ M := by
  induction D using Finset.induction_on generalizing A b z with
  | empty =>
    rw [rows_empty,one_mul,cut_apply]
    by_cases hd : Disjoint A U
    case neg => rw [ite_eq_right hd,mul_zero]; exact M.zero_mem
    rw [ite_eq_left hd]
    rcases bundle_entry h v b (A ∪ U) with ht|ht
    · rw [ht,mul_zero]; exact M.zero_mem
    rw [ht]
    have he : m < (A ∪ U).card := hu.trans_le (card_le_card subset_union_right)
    have hh := hz [A ∪ U] (by
      intro I hi
      rw [List.mem_singleton.mp hi]
      omega)
      (by simp [Boxes,card_union_of_disjoint hd,add_comm])
      (by rw [Weight,List.map_singleton,List.sum_singleton,mass_union hd]
          simp [show mass (∅ : Col n) = 0 by simp [mass],add_comm])
      ⟨_,List.mem_singleton_self _,he⟩
    simpa only [valAt,List.map_singleton,List.prod_singleton] using hh
  | @insert i D hi ih =>
    rw [card_insert_of_notMem hi,mass_insert hi] at hz
    rw [rows_insert P D hi,mul_comm (line _),mul_assoc,inverse_fixed h,
      mul_add,mul_add,mul_sum,plus,plus,Grass.sum,mul_add,mul_add,mul_sum]
    refine M.add_mem (M.add_mem ?_ (M.sum_mem fun j hj => ?_)) ?_
    · rw [mul_left_comm _ (C _),C_mul,← mul_assoc]
      exact ih false (hz.linear h b i (by omega) (by omega))
    · rw [mul_left_comm _ (C _),C_mul,← mul_assoc]
      have hc := card_erase_of_mem hj
      have hm := mass_erase hj
      have := card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
      exact ih b (hz.quad h i j (by omega) (by omega))
    by_cases ha : i ∈ A
    · rw [lower_cut_zero ha,mul_zero,Grass.zero,mul_zero]
      exact M.zero_mem
    rw [← cut_insert ha]
    apply ih b
    rw [card_insert_of_notMem ha,mass_insert ha]
    convert hz using 1 <;> omega

theorem absorb_slices (h : Alternating P) (b c : Bool) (j k : ℕ)
    (hu : m < U.card)
    (hz : Target P v M m (U.card + D.card) (mass U + mass D) z) :
    z * (rows P D * (slice j (bundle P v b) * slice k (bundle P v c))).atSet U ∈ M := by
  rcases slice_bundle h v j k b c with he|⟨t,he⟩
  · rw [he,mul_zero,Grass.zero,mul_zero]; exact M.zero_mem
  rw [he,rows_slice]
  split
  · rw [← cut_empty (bundle P v t)]
    exact absorb h t hu (by simpa [show mass (∅ : Col n) = 0 by simp [mass]] using hz)
  rw [mul_zero]
  exact M.zero_mem

end
end PhaseTwo.ManuscriptLate.Pf
