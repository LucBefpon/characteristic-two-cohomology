import PhaseTwo.ManuscriptLinearBlock
import PhaseTwo.ManuscriptLateStraightening

/-! # Section 12, shuffling a nonsymmetric pair of minors -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}

variable [CharP R 2] {I H J L : Col n}
    {Z : Mat n R} {P : AddSubgroup R} {w : Word n}

theorem row_shuffle (Z : Mat n R) (I H A B U : Col n) :
    (∑ T ∈ U.powerset, block Z A T I ∅ * block Z B (U \ T) H ∅) =
      ∑ X ∈ I.powerset, ∑ Y ∈ H.powerset,
        (minor Z A X * minor Z B Y) * block Z.transpose (I \ X) (H \ Y) U ∅ := by
  simp only [block_product,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  rw [transpose Z T,transpose Z (U \ T),mul_mul_mul_comm]

theorem larger_row (h : Worst Z P [(I,H),(J,L)]) (q : Fault I J)
    {X Y : Col n} (hx : X ∈ H.powerset) (hy : Y ∈ L.powerset) :
    (minor Z q.A X * minor Z q.B Y) * block Z.transpose (H \ X) (L \ Y) q.pool ∅ ∈ P := by
  by_cases ha : q.A.card = X.card
  case neg => rw [minor_wrong _ _ _ ha,zero_mul,zero_mul]; exact P.zero_mem
  by_cases hb : q.B.card = Y.card
  case neg => rw [minor_wrong _ _ _ hb,mul_zero,zero_mul]; exact P.zero_mem
  by_cases hzero : block Z.transpose (H \ X) (L \ Y) q.pool ∅ = 0
  · rw [hzero,mul_zero]; exact P.zero_mem
  obtain ⟨hd,he,hc⟩ := block_fixed hzero
  obtain ⟨⟨hi,hI⟩,⟨hj,hJ⟩⟩ : (0 < I.card ∧ I.card = H.card) ∧
      0 < J.card ∧ J.card = L.card := h.two
  have ht := q.taller
  have hs := heights h
  obtain ⟨hA,dA,mA,vA⟩ := part_spec Z ha
  obtain ⟨hB,dB,mB,vB⟩ := part_spec Z hb
  let M := (H \ X) ∪ (L \ Y)
  have hm : M.card = q.pool.card := he
  have hM : Legal [(q.pool,M)] := single_legal.mpr
    ⟨show 0 < q.pool.card by omega,hm.symm⟩
  rw [hc,← transpose Z q.pool M,← vA,← vB,← value_one,← value_append,← value_append]
  apply h.accepts
  · exact (legal_append _ _).mpr ⟨(legal_append _ _).mpr ⟨hA,hB⟩,hM⟩
  · have hx' := card_sdiff_add_card_eq_card (mem_powerset.mp hx)
    have hy' := card_sdiff_add_card_eq_card (mem_powerset.mp hy)
    rw [degree_append,degree_append,dA,dB]
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      card_union_of_disjoint hd] at he ⊢
    omega
  right
  constructor
  · have hx' := mass_split (mem_powerset.mp hx)
    have hy' := mass_split (mem_powerset.mp hy)
    have hq := q.weights
    rw [content_append,content_append,mA,mB]
    simp only [content,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,M,mass_union hd]
    omega
  left
  have hh := larger_score hs (show I.card < q.pool.card by omega)
  rw [score_append]
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact hh.trans_le (Nat.le_add_left _ _)

theorem larger_col (h : Worst Z P [(I,H),(J,L)]) (q : Fault H L)
    {X Y : Col n} (hx : X ∈ I.powerset) (hy : Y ∈ J.powerset) :
    (minor Z.transpose q.A X * minor Z.transpose q.B Y) * block Z (I \ X) (J \ Y) q.pool ∅ ∈ P := by
  by_cases ha : q.A.card = X.card
  case neg => rw [minor_wrong _ _ _ ha,zero_mul,zero_mul]; exact P.zero_mem
  by_cases hb : q.B.card = Y.card
  case neg => rw [minor_wrong _ _ _ hb,mul_zero,zero_mul]; exact P.zero_mem
  by_cases hzero : block Z (I \ X) (J \ Y) q.pool ∅ = 0
  · rw [hzero,mul_zero]; exact P.zero_mem
  obtain ⟨hd,he,hc⟩ := block_fixed hzero
  obtain ⟨⟨hi,hI⟩,⟨hj,hJ⟩⟩ : (0 < I.card ∧ I.card = H.card) ∧
      0 < J.card ∧ J.card = L.card := h.two
  have ht := q.taller
  have hs := heights h
  obtain ⟨hA,dA,mA,vA⟩ := part_spec Z ha.symm
  obtain ⟨hB,dB,mB,vB⟩ := part_spec Z hb.symm
  let M := (I \ X) ∪ (J \ Y)
  have hm : M.card = q.pool.card := he
  have hM : Legal [(M,q.pool)] := single_legal.mpr
    ⟨show 0 < M.card by omega,hm⟩
  rw [hc,← transpose Z X q.A,← transpose Z Y q.B,← vA,← vB,← value_one,← value_append,← value_append]
  apply h.accepts
  · exact (legal_append _ _).mpr ⟨(legal_append _ _).mpr ⟨hA,hB⟩,hM⟩
  · have hx' := card_sdiff_add_card_eq_card (mem_powerset.mp hx)
    have hy' := card_sdiff_add_card_eq_card (mem_powerset.mp hy)
    rw [degree_append,degree_append,dA,dB]
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      card_union_of_disjoint hd] at he ⊢
    omega
  right
  constructor
  · have hx' := mass_split (mem_powerset.mp hx)
    have hy' := mass_split (mem_powerset.mp hy)
    have hq := q.weights
    rw [content_append,content_append,mA,mB]
    simp only [content,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mass_union hd]
    omega
  left
  have hh := larger_score hs (show I.card < M.card by omega)
  rw [score_append]
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact hh.trans_le (Nat.le_add_left _ _)

end
end PhaseTwo.ManuscriptLate.LinearCone
