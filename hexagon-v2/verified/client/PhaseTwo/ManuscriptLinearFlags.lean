import PhaseTwo.ManuscriptLinearSpan
import PhaseTwo.ManuscriptLateIndependence

/-! # Section 12, ordered minors as a single flag tableau -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


variable {I J : Sets n}

theorem cut_e (I : Sets n) (t : ℕ) :
    below (I.image e) (2*t) = (I ∩ front n t).image e := by
  ext a
  simp only [below,mem_filter,mem_image,mem_inter,mem_front]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨i,⟨hi,by simp only [e] at h;omega⟩,rfl⟩
  rintro ⟨i,⟨hi,h⟩,rfl⟩
  exact ⟨⟨i,hi,rfl⟩,by simp only [e];omega⟩

theorem cut_f (I : Sets n) (t : ℕ) :
    below (I.image f) t = (I ∩ front n (t/2)).image f := by
  ext a
  simp only [below,mem_filter,mem_image,mem_inter,mem_front]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨i,⟨hi,by simp only [f] at h;omega⟩,rfl⟩
  rintro ⟨i,⟨hi,h⟩,rfl⟩
  exact ⟨⟨i,hi,rfl⟩,by simp only [f];omega⟩

theorem cut_pairs (I J T : Sets n) :
    (I.image e ∪ J.image f) ∩ pairs T = (I ∩ T).image e ∪ (J ∩ T).image f := by
  ext a
  simp only [mem_inter,mem_union,mem_pairs,mem_image]
  constructor
  · rintro ⟨(⟨i,hi,rfl⟩|⟨i,hi,rfl⟩),h⟩
    · exact .inl ⟨i,⟨hi,by simpa only [idx_e] using h⟩,rfl⟩
    exact .inr ⟨i,⟨hi,by simpa only [idx_f] using h⟩,rfl⟩
  rintro (⟨i,⟨hi,h⟩,rfl⟩|⟨i,⟨hi,h⟩,rfl⟩)
  · exact ⟨.inl ⟨i,hi,rfl⟩,by rwa [idx_e]⟩
  exact ⟨.inr ⟨i,hi,rfl⟩,by rwa [idx_f]⟩

theorem single_good (I : Sets n) : Admissible (I.image f) := by
  intro t
  have he := cut_pairs ∅ I (front n t)
  simp only [image_empty,empty_union,empty_inter] at he
  rw [he,card_image_of_injective _ finj]
  exact (card_le_card inter_subset_right).trans (front_le _ _)

theorem first (I J : Sets n) (h : I ⊆ J) : Before (J.image f) (I.image f) := by
  refine ⟨card_le_card (image_mono f h),fun t => card_le_card ?_⟩
  exact filter_subset_filter _ (image_mono f h)

theorem same (h : Before (I.image e) (J.image e)) : Before (I.image f) (J.image f) := by
  constructor
  · simpa only [card_image_of_injective _ einj,card_image_of_injective _ finj] using h.1
  intro t
  simpa only [cut_e,cut_f,card_image_of_injective _ einj,card_image_of_injective _ finj]
    using h.2 (2*(t/2))

theorem partition (I T : Sets n) : (Iᶜ ∩ T).card + (I ∩ T).card = T.card := by
  rw [← card_union_of_disjoint]
  · rw [← union_inter_distrib_right,union_comm,sup_compl_eq_top,top_eq_univ,univ_inter]
  exact disjoint_left.mpr fun i h h' => mem_compl.mp (mem_inter.mp h).1 (mem_inter.mp h').1

theorem opposite (h : Before (I.image f) (J.image f)) : Before (Jᶜ.image f) (Iᶜ.image f) := by
  constructor
  · have hl := h.1
    simp only [card_image_of_injective _ finj,card_compl] at hl ⊢
    exact Nat.sub_le_sub_left hl _
  intro t
  have hl := h.2 t
  rw [cut_f,cut_f,card_image_of_injective _ finj,card_image_of_injective _ finj] at hl ⊢
  have hi := partition I (front n (t/2))
  have hj := partition J (front n (t/2))
  omega

theorem bridge (h : Admissible (I.image e ∪ J.image f)) :
    Before (Jᶜ.image f) (I.image f) := by
  have hc := h.bound
  rw [(merged_spec _ _).1] at hc
  constructor
  · rw [card_image_of_injective _ finj,card_image_of_injective _ finj,card_compl,Fintype.card_fin]
    omega
  intro t
  rw [cut_f,cut_f,card_image_of_injective _ finj,card_image_of_injective _ finj]
  by_cases ht : t/2 ≤ n
  · have ha := h (t/2)
    rw [cut_pairs,(merged_spec _ _).1] at ha
    have hh := partition J (front n (t/2))
    rw [front_card ht] at hh
    omega
  have he : front n (t/2) = univ := by
    ext i
    simp only [mem_front,mem_univ,iff_true]
    omega
  rw [he,inter_univ,inter_univ,card_compl,Fintype.card_fin]
  omega

end
end PhaseTwo.ManuscriptLate.LinearCone
