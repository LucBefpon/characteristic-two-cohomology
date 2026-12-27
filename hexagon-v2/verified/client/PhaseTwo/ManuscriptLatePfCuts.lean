import PhaseTwo.ManuscriptLatePfVector

/-! # Proposition 12.1, divided contractions on the squarefree algebra -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}

theorem cut_add (A : Finset α) (x y : Grass α R) : cut A (x+y) = cut A x + cut A y := by
  ext s
  simp only [cut_apply,plus]
  split <;> simp

theorem cut_sum {ι : Type} (A : Finset α) (s : Finset ι) (x : ι → Grass α R) :
    cut A (∑ i ∈ s, x i) = ∑ i ∈ s, cut A (x i) := by
  ext t
  simp only [cut_apply,Grass.sum]
  split <;> simp

theorem cut_C (A : Finset α) (a : R) (x : Grass α R) :
    cut A (C a*x) = C a*cut A x := by
  ext s
  simp only [cut_apply,C_mul]
  split <;> simp

theorem cut_lower (A : Finset α) (i : α) (x : Grass α R) :
    cut A (lower i x) = lower i (cut A x) := by
  ext s
  simp only [cut_apply,lower_apply,disjoint_insert_right,union_insert,mem_union]
  split_ifs <;> first | rfl | tauto

theorem overlap {A : Finset α} {i : α} (hi : i ∈ A) (x : Grass α R) : cut A (lower i x) = 0 := by
  ext s
  simp [cut_apply,lower_apply,hi,Grass.zero]

theorem transmit (A : Finset α) (i : α) (x : Grass α R) (hi : i ∉ A) :
    cut A (lower i x) = cut (insert i A) x := by rw [cut_lower,cut_insert hi]

abbrev subsets (n b : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard b

@[simp] theorem mem_subsets {b : ℕ} {A : Finset (Fin n)} : A ∈ subsets n b ↔ A.card = b := by
  simp [subsets]

theorem incidence {T : Type} [AddCommMonoid T] (b : ℕ) (F : Fin n → Finset (Fin n) → T)
    (hz : ∀ i B, i ∈ B → F i B = 0) :
    (∑ A ∈ subsets n (b+1), ∑ i ∈ A, F i (A.erase i)) =
    ∑ B ∈ subsets n b, ∑ i, F i B := by
  have hA (A : Finset (Fin n)) :
      (∑ i ∈ A, F i (A.erase i)) = ∑ i, if i ∈ A then F i (A.erase i) else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  simp only [hA]
  rw [sum_comm,sum_comm (s := subsets n b)]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have hf : (∑ B ∈ subsets n b, F i B) =
      ∑ B ∈ (subsets n b).filter (i ∉ ·), F i B := by
    symm
    exact sum_subset (filter_subset _ _) fun B hB h => hz i B
      (by by_contra hn; exact h (mem_filter.mpr ⟨hB,hn⟩))
  rw [hf]
  refine sum_bij' (fun A _ => A.erase i) (fun B _ => insert i B) ?_ ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨hA,hi⟩ := mem_filter.mp h
    simp [card_erase_of_mem hi,mem_subsets.mp hA]
  · intro B h
    obtain ⟨hB,hi⟩ := mem_filter.mp h
    simp [card_insert_of_notMem hi,mem_subsets.mp hB]
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  exact fun _ _ => rfl

def contract (b : ℕ) (W : Grass (Letter n) R) :=
  ∑ A ∈ subsets n b, cut (pairs A) W

theorem contract_zero (W : Grass (Letter n) R) : contract 0 W = W := by
  simp [contract,subsets,pairs_empty,cut_empty]

theorem contract_lower (i : Letter n) (b : ℕ) (W : Grass (Letter n) R) :
    lower i (contract b W) = contract b (lower i W) := by
  simp only [contract,lower_sum,cut_lower]
end
end PhaseTwo.ManuscriptLate.Pf
