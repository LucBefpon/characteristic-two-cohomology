import PhaseTwo.ManuscriptLateSymplecticPairs

/-! # Proposition 12.1, replacing full symplectic pairs in a column

The two complementary products in the squarefree algebra agree.
Take the specified coefficient after multiplying by the unpaired
rows. Overlaps vanish automatically by the repeated-row identity.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}

def pairs (s : Finset (Fin n)) : Col n := univ.filter fun a => idx a ∈ s

@[simp] theorem mem_pairs {s : Finset (Fin n)} {a : Letter n} :
    a ∈ pairs s ↔ idx a ∈ s := by simp [pairs]

theorem pairs_empty : pairs (∅ : Finset (Fin n)) = ∅ := by ext; simp

theorem pairs_insert (s : Finset (Fin n)) (i : Fin n) :
    pairs (insert i s) = insert (e i) (insert (f i) (pairs s)) := by
  ext a
  simp only [mem_pairs,mem_insert]
  constructor
  · rintro (hi|h)
    · rcases letter a with he|he
      · exact .inl (hi ▸ he)
      exact .inr (.inl (hi ▸ he))
    exact .inr (.inr h)
  rintro (rfl|rfl|h)
  · exact .inl (idx_e _)
  · exact .inl (idx_f _)
  exact .inr h

theorem pairs_card (s : Finset (Fin n)) : (pairs s).card = 2*s.card := by
  induction s using Finset.induction_on with
  | empty => simp [pairs_empty]
  | insert i s hi ih =>
    rw [pairs_insert,card_insert_of_notMem (by simp [e_ne_f,idx_e,hi]),
      card_insert_of_notMem (by simp [idx_f,hi]),ih,card_insert_of_notMem hi]
    omega

theorem rows_pairs (Z : Matrix (Letter n) α R) (s : Finset (Fin n)) :
    rows Z (pairs s) = ∏ i ∈ s, Grass.pair (Z (e i)) (Z (f i)) := by
  induction s using Finset.induction_on with
  | empty => rw [pairs_empty,rows_empty,prod_empty]
  | insert i s hi ih =>
    rw [pairs_insert,rows_insert _ _ (by simp [e_ne_f,idx_e,hi]),
      rows_insert _ _ (by simp [idx_f,hi]),ih,prod_insert hi,Grass.pair,mul_assoc]

theorem sum_rows_pairs (Z : Matrix (Letter n) α R) (s : Finset (Fin n)) :
    (∑ J ∈ s.powerset, rows Z (pairs J)) =
      ∏ i ∈ s, (1 + Grass.pair (Z (e i)) (Z (f i))) := by
  simp only [rows_pairs,prod_one_add]

variable [CharP R 2]

theorem pairs_exchange (Z : Matrix (Letter n) α R) (h : Z.transpose * sympJ R n * Z = 0)
    (s : Finset (Fin n)) (A : Col n) (H : Finset α) :
    (∑ I ∈ s.powerset, (rows Z A * rows Z (pairs I)).atSet H) =
      ∑ I ∈ (sᶜ).powerset, (rows Z A * rows Z (pairs I)).atSet H := by
  have hh := factors_complement _ _ (isotropic Z h) s
  rw [← sum_rows_pairs,← sum_rows_pairs] at hh
  exact (Grass.sum _ _ H).symm.trans (by rw [← mul_sum,hh,mul_sum,Grass.sum])

theorem exchange (Z : Matrix (Letter n) α R) (h : Z.transpose * sympJ R n * Z = 0)
    (s : Finset (Fin n)) (A : Col n) (H : Finset α)
    (ha : Disjoint A (pairs s)) (hc : (A ∪ pairs s).card = H.card) :
    minor Z (A ∪ pairs s) H =
      ∑ I ∈ (sᶜ).powerset, (rows Z A * rows Z (pairs I)).atSet H := by
  rw [← pairs_exchange Z h,sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))]
  · rw [minor,rows,prod_union ha]; rfl
  intro J hJ hn
  have hj := mem_powerset.mp hJ
  have hd : Disjoint A (pairs J) := ha.mono_right fun _ he => mem_pairs.mpr (hj (mem_pairs.mp he))
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hj,hn⟩)
  have he : (A ∪ pairs J).card ≠ H.card := by
    rw [card_union_of_disjoint hd,pairs_card,← hc,card_union_of_disjoint ha,pairs_card]
    omega
  have hh := minor_wrong Z _ _ he
  rw [minor,rows,prod_union hd] at hh
  exact hh

end
end PhaseTwo.ManuscriptLate.Minors
