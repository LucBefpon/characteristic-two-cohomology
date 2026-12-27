import PhaseTwo.ManuscriptLateStraightenLarger

/-! # Proposition 12.1, ordering two successive minors -/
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

theorem across (hz : Z.transpose = Z) (h : Worst Z P [(I,H),(J,L)]) : Before H J := by
  obtain ⟨⟨hi,hI⟩,⟨hj,hJ⟩⟩ : (0 < I.card ∧ I.card = H.card) ∧
      0 < J.card ∧ J.card = L.card := h.two
  have hh := heights h
  by_contra hn
  obtain ⟨q⟩ := fault (show J.card ≤ H.card by omega) hn
  let g := fun T => block Z q.A T I ∅ * block Z q.B (q.pool \ T) L ∅
  have hs : (∑ T ∈ q.pool.powerset, g T) ∈ P := by
    unfold g
    rw [cross_shuffle Z hz]
    exact P.sum_mem fun X hX => P.sum_mem fun Y hY => larger h q hX hY
  have he : value Z [(I,H),(J,L)] = g q.T := by
    unfold g
    rw [value_two,q.rest,block_of _ q.dA (disjoint_empty_right _),
      block_of _ q.dB (disjoint_empty_right _),q.left,q.right,union_empty,union_empty,
      symmetric Z hz I H]
  apply h.bad
  rw [he]
  refine force (g := g) q.source hs ?_
  intro T hT hne hnT
  unfold g at hnT ⊢
  obtain ⟨ha,hc,he⟩ := block_fixed (left_ne_zero_of_mul hnT)
  obtain ⟨hb,hc',he'⟩ := block_fixed (right_ne_zero_of_mul hnT)
  have hm := q.preserve hT ha hb
  have hw := q.cheaper hT ha (hc.trans hI) hne
  rw [he,he',symmetric Z hz _ I,← value_two]
  refine h.accepts _ (double_legal.mpr ⟨⟨hi,hc.symm⟩,⟨?_,hc'⟩⟩) ?_ (.inr ⟨?_,.inr ⟨?_,?_⟩⟩)
  · change 0 < (q.B ∪ (q.pool \ T)).card
    omega
  · simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hc',hJ]
  · simp only [content,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hc',hJ]
  intro l
  simp only [record,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append]
  exact List.Lex.cons (List.Lex.cons (List.Lex.rel hw))

end
end PhaseTwo.ManuscriptLate.Minors
