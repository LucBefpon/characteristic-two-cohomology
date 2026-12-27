import PhaseTwo.ManuscriptLinearShuffle

/-! # Section 12, both ordered sides of a bitableau -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}

variable [CharP R 2] {I H J L : Col n}
    {Z : Mat n R} {P : AddSubgroup R} {w : Word n}

theorem order_row (h : Worst Z P [(I,H),(J,L)]) : Before I J := by
  obtain ⟨⟨hi,hI⟩,⟨hj,hJ⟩⟩ : (0 < I.card ∧ I.card = H.card) ∧
      0 < J.card ∧ J.card = L.card := h.two
  have hh := heights h
  by_contra hn
  obtain ⟨q⟩ := fault (show J.card ≤ I.card by omega) hn
  let g := fun T => block Z q.A T H ∅ * block Z q.B (q.pool \ T) L ∅
  have hs : (∑ T ∈ q.pool.powerset, g T) ∈ P := by
    unfold g
    rw [row_shuffle]
    exact P.sum_mem fun X hX => P.sum_mem fun Y hY => larger_row h q hX hY
  have he : value Z [(I,H),(J,L)] = g q.T := by
    unfold g
    rw [value_two,q.rest,block_of _ q.dA (disjoint_empty_right _),
      block_of _ q.dB (disjoint_empty_right _),q.left,q.right,union_empty,union_empty]
  apply h.bad
  rw [he]
  refine force (g := g) q.source hs ?_
  intro T hT hne hnT
  unfold g at hnT ⊢
  obtain ⟨ha,hc,he⟩ := block_fixed (left_ne_zero_of_mul hnT)
  obtain ⟨hb,hc',he'⟩ := block_fixed (right_ne_zero_of_mul hnT)
  have hm := q.preserve hT ha hb
  have hw := q.cheaper hT ha (hc.trans hI.symm) hne
  rw [he,he',← value_two]
  refine h.accepts _ (double_legal.mpr ⟨⟨?_,hc⟩,⟨?_,hc'⟩⟩) ?_ (.inr ⟨?_,.inr ⟨?_,?_⟩⟩)
  · change 0 < (q.A ∪ T).card; omega
  · change 0 < (q.B ∪ (q.pool \ T)).card; omega
  · simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hc,hc',hI,hJ]
  · simp only [content,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hc,hc',hI,hJ]
  intro l
  simp only [record,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,hc,hI]
  exact List.Lex.cons (List.Lex.rel hw)

theorem order_col (h : Worst Z P [(I,H),(J,L)]) : Before H L := by
  obtain ⟨⟨hi,hI⟩,⟨hj,hJ⟩⟩ : (0 < I.card ∧ I.card = H.card) ∧
      0 < J.card ∧ J.card = L.card := h.two
  have hh := heights h
  by_contra hn
  obtain ⟨q⟩ := fault (show L.card ≤ H.card by omega) hn
  let g := fun T => block Z.transpose q.A T I ∅ * block Z.transpose q.B (q.pool \ T) J ∅
  have hs : (∑ T ∈ q.pool.powerset, g T) ∈ P := by
    unfold g
    rw [row_shuffle]
    simp only [Matrix.transpose_transpose]
    exact P.sum_mem fun X hX => P.sum_mem fun Y hY => larger_col h q hX hY
  have he : value Z [(I,H),(J,L)] = g q.T := by
    unfold g
    rw [value_two,q.rest,block_of _ q.dA (disjoint_empty_right _),
      block_of _ q.dB (disjoint_empty_right _),q.left,q.right,union_empty,union_empty,
      transpose Z I H,transpose Z J L]
  apply h.bad
  rw [he]
  refine force (g := g) q.source hs ?_
  intro T hT hne hnT
  unfold g at hnT ⊢
  obtain ⟨ha,hc,he⟩ := block_fixed (left_ne_zero_of_mul hnT)
  obtain ⟨hb,hc',he'⟩ := block_fixed (right_ne_zero_of_mul hnT)
  have hm := q.preserve hT ha hb
  have hw := q.cheaper hT ha (hc.trans hI) hne
  rw [he,he',← transpose Z I,← transpose Z J,← value_two]
  refine h.accepts _ (double_legal.mpr ⟨⟨hi,hc.symm⟩,⟨hj,hc'.symm⟩⟩) ?_ (.inr ⟨?_,.inr ⟨?_,?_⟩⟩)
  · rfl
  · simp only [content,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · rfl
  intro l
  simp only [record,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append]
  exact List.Lex.cons (List.Lex.cons (List.Lex.rel hw))

theorem both_ordered (h : Worst Z P w) :
    (w.map Prod.fst).Pairwise Before ∧ (w.map Prod.snd).Pairwise Before := by
  suffices (w.map Prod.fst).IsChain Before ∧ (w.map Prod.snd).IsChain Before from
    ⟨this.1.pairwise,this.2.pairwise⟩
  induction w generalizing P with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      obtain ⟨_,ha⟩ := Worst.focus (u := [x,y]) (p := []) (q := l) (Z := Z) (P := P)
        (by simpa using h)
      obtain ⟨_,hb⟩ := Worst.focus (u := y::l) (p := [x]) (q := []) (Z := Z) (P := P)
        (by simpa using h)
      exact ⟨List.isChain_cons_cons.mpr ⟨order_row ha,(ih hb).1⟩,
        List.isChain_cons_cons.mpr ⟨order_col ha,(ih hb).2⟩⟩

end
end PhaseTwo.ManuscriptLate.LinearCone
