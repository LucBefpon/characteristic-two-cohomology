import PhaseTwo.ManuscriptLateAdmissible

/-! # Proposition 12.1, straightening an inadmissible column

This is an identity in the original coefficient ring. In particular
no passage to its reduction is required to discard long columns.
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

theorem mass_le (I : Col n) : mass I ≤ mass (univ : Col n) :=
  sum_le_sum_of_subset (subset_univ _)

theorem outside {I : Col n} {s J : Finset (Fin n)}
    (hc : (absent I s).card < (full I s).card)
    (hj : J ⊆ (full I s)ᶜ) (he : J.card = (full I s).card)
    (hd : Disjoint (I \ pairs (full I s)) (pairs J)) : ¬ J ⊆ s := by
  intro h
  have hh : J ⊆ absent I s := by
    intro i hi
    have hn : i ∉ full I s := mem_compl.mp (hj hi)
    refine mem_filter.mpr ⟨h hi,fun ha => ?_,fun ha => ?_⟩
    · exact disjoint_left.mp hd (mem_sdiff.mpr ⟨ha,by simp [idx_e,hn]⟩) (by simp [idx_e,hi])
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨ha,by simp [idx_f,hn]⟩) (by simp [idx_f,hi])
  have := card_le_card hh
  omega

variable [CharP R 2]

theorem improve (Z : Matrix (Letter n) α R) (h : Z.transpose * sympJ R n * Z = 0)
    {I : Col n} {H : Finset α} (hn : ¬ Admissible I) (he : I.card = H.card) :
    ∃ (S : Finset (Finset (Fin n))) (g : Finset (Fin n) → R),
      minor Z I H = ∑ J ∈ S, g J ∧
      ∀ J ∈ S, g J ≠ 0 → ∃ I' : Col n,
        I'.card = I.card ∧ mass I < mass I' ∧ g J = minor Z I' H := by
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
  refine ⟨(Dᶜ).powerset,fun J => (rows Z A * rows Z (pairs J)).atSet H,?_,?_⟩
  · exact (congrArg (fun U => minor Z U H) ha.symm).trans (exchange Z h D A H hd (by rwa [ha]))
  intro J hJ hnJ
  change (rows Z A * rows Z (pairs J)).atSet H ≠ 0 at hnJ
  have hd' : Disjoint A (pairs J) := by
    by_contra hdis
    exact hnJ (by rw [repeat_rows _ _ hdis,Grass.zero])
  have hh : (rows Z A * rows Z (pairs J)).atSet H = minor Z (A ∪ pairs J) H := by
    unfold minor rows
    rw [prod_union hd']
  have hc : (A ∪ pairs J).card = I.card := by
    by_contra hne
    exact hnJ (hh.trans (minor_wrong Z _ _ (hne ∘ (·.trans he.symm))))
  refine ⟨_,hc,?_,hh⟩
  have hj : J.card = D.card := by
    have hD := congrArg Finset.card ha
    rw [card_union_of_disjoint hd,pairs_card] at hD
    rw [card_union_of_disjoint hd',pairs_card] at hc
    omega
  have hout := outside hlt (mem_powerset.mp hJ) hj hd'
  have hmass : mass (pairs D) < mass (pairs J) :=
    (mass_lt (show D ⊆ front n t from filter_subset _ _)).trans_le (mass_ge hout)
  rw [mass_union hd',← ha,mass_union hd]
  omega

theorem long_minor_zero (Z : Matrix (Letter n) α R) (h : Z.transpose * sympJ R n * Z = 0)
    (I : Col n) (H : Finset α) (hi : n < I.card) : minor Z I H = 0 := by
  by_cases he : I.card = H.card
  case neg => exact minor_wrong _ _ _ he
  have hn : ¬ Admissible I := fun he => hi.not_ge he.bound
  obtain ⟨S,g,hg,hh⟩ := improve Z h hn he
  rw [hg]
  apply sum_eq_zero
  intro J hJ
  by_contra hne
  obtain ⟨I',hc,hlt,hg'⟩ := hh J hJ hne
  exact hne (hg'.trans (long_minor_zero Z h I' H (hc ▸ hi)))
termination_by mass (univ : Col n) - mass I
decreasing_by have := mass_le I'; omega

end
end PhaseTwo.ManuscriptLate.Minors
