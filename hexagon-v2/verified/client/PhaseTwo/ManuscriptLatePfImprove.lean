import PhaseTwo.ManuscriptLatePfExchange

/-! # Proposition 12.1, straightening inadmissible principal minors -/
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

theorem MatrixRelations.improve (h : MatrixRelations P v) (hn : ¬ Admissible I) :
    ∃ (S : Finset (Finset (Fin n))) (g : Finset (Fin n) → R),
      (extended P v).atSet I = ∑ J ∈ S, g J ∧
      ∀ J ∈ S, g J ≠ 0 → ∃ I' : Col n,
        I'.card = I.card ∧ mass I < mass I' ∧ g J = (extended P v).atSet I' := by
  unfold Admissible at hn
  push Not at hn
  obtain ⟨t,ht⟩ := hn
  let s := front n t
  let D := full I s
  let A := I \ pairs D
  have hd : Disjoint A (pairs D) := Finset.sdiff_disjoint
  have ha : A ∪ pairs D = I := Finset.sdiff_union_of_subset (full_sub I s)
  have hlt : (absent I s).card < D.card := by
    have := count I s
    have hh : s.card ≤ t := front_le _ _
    change t < (I ∩ pairs s).card at ht
    unfold D
    omega
  have he := h.complement I.card D
  have hh := congrArg (fun X => X.atSet A) he
  simp only [partialSum,Grass.sum] at hh
  refine ⟨Dᶜ.powerset,fun J => (cut (pairs J) (slice I.card (extended P v))).atSet A,?_,?_⟩
  · rw [← hh,sum_eq_single_of_mem D (mem_powerset.mpr (Subset.refl D))]
    · rw [cut_apply,ite_eq_left hd.symm,union_comm,ha,slice_apply,ite_eq_left rfl]
    intro J hJ hn
    rw [cut_apply,slice_apply]
    split
    · rename_i hj
      have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hJ,hn⟩)
      have hc := congrArg Finset.card ha
      rw [card_union_of_disjoint hd,pairs_card] at hc
      rw [card_union_of_disjoint hj,pairs_card,ite_eq_right (by omega)]
    rfl
  intro J hJ hnJ
  dsimp only at hnJ ⊢
  rw [cut_apply,slice_apply] at hnJ
  split_ifs at hnJ with hj hc <;> try contradiction
  refine ⟨pairs J ∪ A,hc,?_,by rw [cut_apply,slice_apply,ite_eq_left hj,ite_eq_left hc]⟩
  have hcard : J.card = D.card := by
    have hD := congrArg Finset.card ha
    rw [card_union_of_disjoint hd,pairs_card] at hD
    rw [card_union_of_disjoint hj,pairs_card] at hc
    omega
  have hout := outside hlt (mem_powerset.mp hJ) hcard hj.symm
  have hmass : mass (pairs D) < mass (pairs J) :=
    (mass_lt (show D ⊆ front n t from filter_subset _ _)).trans_le (mass_ge hout)
  rw [mass_union hj,← ha,mass_union hd]
  omega

end
end PhaseTwo.ManuscriptLate.Pf
