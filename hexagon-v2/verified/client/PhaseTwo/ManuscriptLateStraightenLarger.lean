import PhaseTwo.ManuscriptLateStraightenInside

/-! # Proposition 12.1, the terms containing a larger minor -/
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

/-- Ignore a pair of empty columns, whose determinant is one. -/
def part (I H : Col n) : Word n := if I.card = 0 then [] else [(I,H)]

theorem part_spec (Z : Matrix (Letter n) (Letter n) R) (h : I.card = H.card) :
    Legal (part I H) ∧ degree (part I H) = I.card ∧
      content (part I H) = mass I + mass H ∧ value Z (part I H) = minor Z I H := by
  by_cases hi : I.card = 0
  · have hh := card_eq_zero.mp (h.symm.trans hi)
    have he := card_eq_zero.mp hi
    subst I H
    simp [part,degree,content,value,mass,Legal,minor_empty]
  rw [part,ite_eq_right hi]
  exact ⟨single_legal.mpr ⟨Nat.pos_of_ne_zero hi,h⟩,by simp [degree],by simp [content],value_one⟩

theorem larger_score {a b c : ℕ} (h : b ≤ a) (h' : a < c) : 3^a + 3^b < 3^c := by
  have h1 : 3^b ≤ 3^a := Nat.pow_le_pow_right (by decide) h
  have h2 : 3^(a+1) ≤ 3^c := Nat.pow_le_pow_right (by decide) h'
  have hp : 0 < 3^a := by positivity
  rw [pow_succ] at h2
  omega

variable [CharP R 2]

theorem larger (h : Worst Z P [(I,H),(J,L)]) (q : Fault H J)
    {X Y : Col n} (hx : X ∈ I.powerset) (hy : Y ∈ L.powerset) :
    (minor Z q.A X * minor Z q.B Y) * block Z (I \ X) (L \ Y) q.pool ∅ ∈ P := by
  by_cases ha : q.A.card = X.card
  case neg => rw [minor_wrong _ _ _ ha,zero_mul,zero_mul]; exact P.zero_mem
  by_cases hb : q.B.card = Y.card
  case neg => rw [minor_wrong _ _ _ hb,mul_zero,zero_mul]; exact P.zero_mem
  by_cases hzero : block Z (I \ X) (L \ Y) q.pool ∅ = 0
  · rw [hzero,mul_zero]; exact P.zero_mem
  obtain ⟨hd,he,hc⟩ := block_fixed hzero
  obtain ⟨⟨_,hI⟩,⟨_,hJ⟩⟩ : (0 < I.card ∧ I.card = H.card) ∧
      0 < J.card ∧ J.card = L.card := h.two
  have ht := q.taller
  have hs := heights h
  obtain ⟨hA,dA,mA,vA⟩ := part_spec Z ha
  obtain ⟨hB,dB,mB,vB⟩ := part_spec Z hb
  let M := (I \ X) ∪ (L \ Y)
  have hm : M.card = q.pool.card := he
  have hM : Legal [(M,q.pool)] := single_legal.mpr ⟨by change 0 < M.card; omega,hm⟩
  rw [hc,← vA,← vB,← value_one,← value_append,← value_append]
  apply h.accepts
  · exact (legal_append _ _).mpr ⟨(legal_append _ _).mpr ⟨hA,hB⟩,hM⟩
  · have h1 := card_sdiff_add_card_eq_card (mem_powerset.mp hx)
    have h2 := card_sdiff_add_card_eq_card (mem_powerset.mp hy)
    rw [degree_append,degree_append,dA,dB]
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      card_union_of_disjoint hd]
    omega
  right
  constructor
  · have h1 := mass_split (mem_powerset.mp hx)
    have h2 := mass_split (mem_powerset.mp hy)
    have h3 := q.weights
    rw [content_append,content_append,mA,mB]
    simp only [content,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mass_union hd]
    omega
  left
  have hh := larger_score hs (show I.card < M.card by omega)
  rw [score_append]
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact hh.trans_le (Nat.le_add_left _ _)

end
end PhaseTwo.ManuscriptLate.Minors
