import PhaseTwo.ManuscriptLateAssignment

/-! # Proposition 12.1, positions in a column

Use zero-based positions. Admissibility says that a letter occupying
position j lies in pair j or a later pair, exactly the range of the
freely chosen coefficients of the triangular frame.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open CharTwo.ExtensionA204.ConcreteExamples Polynomial
variable {n r m : ℕ} {I H : Col n}

theorem front_image (h : m ≤ n) :
    univ.image (Fin.castLE h) = front n m := by
  ext i
  rw [mem_front,mem_image]
  simp only [mem_univ,true_and]
  exact Set.ext_iff.mp (Fin.range_castLE h) i

theorem front_card (h : m ≤ n) : (front n m).card = m := by
  rw [← front_image h,card_image_of_injective _ (Fin.strictMono_castLE h).injective]
  simp

theorem front_val (h : m ≤ n) : (front n m).image Fin.val = range m := by
  ext i
  simp only [mem_image,mem_front,mem_range]
  exact ⟨by rintro ⟨j,hj,rfl⟩; exact hj,fun hi => ⟨⟨i,hi.trans_le h⟩,hi,rfl⟩⟩

theorem front_min (h : m ≤ n) {J : Finset (Fin n)} (hc : J.card = m) (hne : J ≠ front n m) :
    ∑ i ∈ front n m, i.val < ∑ i ∈ J, i.val := by
  let B := front n m
  have hh : B.card = J.card := (front_card h).trans hc.symm
  have hn : (B \ J).Nonempty := nonempty_iff_ne_empty.mpr fun e =>
    hne (eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp e) hh.ge).symm
  have h1 : ∑ i ∈ B \ J, i.val < ∑ _i ∈ B \ J, m :=
    sum_lt_sum_of_nonempty hn fun _ hi => mem_front.mp (mem_sdiff.mp hi).1
  have h2 : ∑ _i ∈ J \ B, m ≤ ∑ i ∈ J \ B, i.val :=
    sum_le_sum fun _ hi => le_of_not_gt (mt mem_front.mpr (mem_sdiff.mp hi).2)
  have he : (B \ J).card = (J \ B).card := by
    have h3 := card_sdiff_add_card_inter B J
    have h4 := card_sdiff_add_card_inter J B
    rw [inter_comm J B] at h4
    omega
  rw [sum_const,he,← sum_const] at h1
  have h3 := sum_union (f := Fin.val) (disjoint_sdiff_inter B J)
  have h4 := sum_union (f := Fin.val) (disjoint_sdiff_inter J B)
  rw [Finset.sdiff_union_inter] at h3
  rw [Finset.sdiff_union_inter,inter_comm J B] at h4
  change ∑ i ∈ B, i.val < _
  omega

def position (I : Col n) (a : Letter n) := (below I a.val).card

theorem position_order (I : Col n) (i : Fin I.card) :
    position I (I.orderEmbOfFin rfl i) = i.val := by
  let a := I.orderEmbOfFin rfl
  have he : below I (a i).val = (front I.card i.val).image a := by
    ext x
    rw [below,mem_filter,mem_image]
    constructor
    · rintro ⟨hx,hlt⟩
      obtain ⟨j,rfl⟩ : x ∈ Set.range a := by rw [show Set.range a = I from range_orderEmbOfFin _ _]; exact hx
      exact ⟨j,mem_front.mpr (a.lt_iff_lt.mp hlt),rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨orderEmbOfFin_mem I _ _,a.strictMono (mem_front.mp hj)⟩
  change (below I (a i).val).card = _
  rw [he,card_image_of_injective _ a.injective,front_card i.isLt.le]

theorem positions (I : Col n) : I.image (position I) = range I.card := by
  conv => lhs; rhs; rw [← image_orderEmbOfFin_univ I rfl]
  rw [image_image]
  rw [show position I ∘ I.orderEmbOfFin rfl = Fin.val from funext (position_order I)]
  ext j
  rw [mem_image,mem_range]
  exact ⟨by rintro ⟨i,_,rfl⟩; exact i.isLt,fun hj => ⟨⟨j,hj⟩,mem_univ _,rfl⟩⟩

theorem position_inj (I : Col n) : Set.InjOn (position I) I := by
  apply (card_image_iff).mp
  rw [positions,card_range]

theorem position_bound {a : Letter n} (ha : a ∈ I) : position I a < I.card := by
  have h := mem_image_of_mem (position I) ha
  rwa [positions,mem_range] at h

theorem position_before {a : Letter n} (ha : a ∈ I) (t : ℕ) :
    position I a < (below I t).card ↔ a.val < t := by
  have h (s u) (he : s ≤ u) : below I s ⊆ below I u := fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le he⟩
  constructor
  · exact fun hp => lt_of_not_ge fun he => hp.not_ge (card_le_card (h _ _ he))
  intro he
  exact card_lt_card ⟨h _ _ he.le,fun h' => (lt_irrefl a.val)
    (mem_filter.mp (h' (mem_filter.mpr ⟨ha,he⟩))).2⟩

theorem Admissible.position_le (h : Admissible I) {a : Letter n} (ha : a ∈ I) :
    position I a ≤ (idx a).val := by
  have he : below I (a.val+1) ⊆ I ∩ pairs (front n ((idx a).val+1)) := by
    intro i hi
    obtain ⟨hI,hh⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hI,mem_pairs.mpr (mem_front.mpr (by simp only [idx]; omega))⟩
  have ht := (position_before ha (a.val+1)).mpr (Nat.lt_add_one _)
  exact Nat.le_of_lt_succ (ht.trans_le ((card_le_card he).trans (h _)))

end
end PhaseTwo.ManuscriptLate.Minors
