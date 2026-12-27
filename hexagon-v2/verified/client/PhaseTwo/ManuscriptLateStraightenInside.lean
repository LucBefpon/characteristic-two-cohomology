import PhaseTwo.ManuscriptLateStraightenColumns

/-! # Proposition 12.1, ordering the two columns of one minor -/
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
variable {I H J U V L : Col n}
variable {Z : Matrix (Letter n) (Letter n) R} {P : AddSubgroup R} {w : Word n}
variable [CharP R 2]

theorem block_nonzero {A T B V : Col n} (h : block Z A T B V ≠ 0) :
    Disjoint A T ∧ Disjoint B V ∧ (A ∪ T).card = (B ∪ V).card ∧
      block Z A T B V = minor Z (A ∪ T) (B ∪ V) := by
  have ha : Disjoint A T := Classical.byContradiction fun hn => h (block_left _ _ _ hn)
  have hb : Disjoint B V := Classical.byContradiction fun hn => h (block_right _ _ _ hn)
  have he := block_of Z ha hb
  exact ⟨ha,hb,Classical.byContradiction fun hn => h (he.trans (minor_wrong Z _ _ hn)),he⟩

theorem block_fixed {A T B : Col n} (h : block Z A T B ∅ ≠ 0) :
    Disjoint A T ∧ (A ∪ T).card = B.card ∧ block Z A T B ∅ = minor Z (A ∪ T) B := by
  obtain ⟨ha,_,hc,he⟩ := block_nonzero h
  rw [union_empty] at hc he
  exact ⟨ha,hc,he⟩

theorem inside (hz : Z.transpose = Z) (h : Worst Z P [(I,H)]) : Before I H := by
  obtain ⟨hi,hc⟩ : 0 < I.card ∧ I.card = H.card := h.one
  by_contra hn
  obtain ⟨q⟩ := fault hc.ge hn
  have hs := shuffle_zero Z hz _ _ _ (q.overflow hc.ge)
  rw [shuffle_apply] at hs
  have ha : block Z q.A q.T q.B (q.pool \ q.T) = minor Z I H := by
    rw [q.rest,block_of _ q.dA q.dB,q.left,q.right]
  apply single_bad h
  rw [← ha]
  refine force (g := fun J => block Z q.A J q.B (q.pool \ J)) q.source (by rw [hs]; exact P.zero_mem) ?_
  intro J hJ hnJ he
  obtain ⟨hd,hd',he',hg⟩ := block_nonzero he
  have hu : (q.A ∪ J).card = I.card := by
    obtain ⟨h1,h2,h3⟩ := q.sizes
    have h4 := card_sdiff_add_card_eq_card (mem_powerset.mp hJ)
    rw [card_union_of_disjoint hd,card_union_of_disjoint hd'] at he'
    rw [card_union_of_disjoint hd]
    omega
  have hm := q.preserve hJ hd hd'
  have hw := q.cheaper hJ hd hu hnJ
  rw [hg,← value_one]
  refine h.accepts _ (single_legal.mpr ⟨hu ▸ hi,he'⟩)
    (by simp [degree,hu]) (.inr ⟨by simp [content,hm],.inr ⟨by simp [score,hu],fun l => ?_⟩⟩)
  simp only [record,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,hu]
  exact List.Lex.cons (List.Lex.rel hw)

end
end PhaseTwo.ManuscriptLate.Minors
