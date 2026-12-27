import PhaseTwo.ManuscriptLateTableaux

/-! # Proposition 12.1, the letters moved at a row violation -/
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

structure Fault (I H : Col n) where
  A : Col n
  T : Col n
  B : Col n
  V : Col n
  threshold : ℕ
  left : A ∪ T = I
  right : B ∪ V = H
  dA : Disjoint A T
  dB : Disjoint B V
  small : ∀ i ∈ V, i.val < threshold
  large : ∀ i ∈ T, threshold ≤ i.val
  excess : A.card < V.card

theorem fault (hc : H.card ≤ I.card) (h : ¬ Before I H) : Nonempty (Fault I H) := by
  have hn : ¬ ∀ t, (below H t).card ≤ (below I t).card := fun e => h ⟨hc,e⟩
  push Not at hn
  obtain ⟨t,ht⟩ := hn
  have hI : below I t ⊆ I := filter_subset _ _
  have hH : below H t ⊆ H := filter_subset _ _
  refine ⟨⟨below I t,I \ below I t,H \ below H t,below H t,t,?_,?_,
    Finset.sdiff_disjoint.symm,Finset.sdiff_disjoint,?_,?_,ht⟩⟩
  · rw [union_comm,Finset.sdiff_union_of_subset hI]
  · exact Finset.sdiff_union_of_subset hH
  · exact fun _ hi => (mem_filter.mp hi).2
  intro a ha
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨ha,h⟩)

theorem cost_union (h : Disjoint I J) : cost (I ∪ J) = cost I + cost J := sum_union h

theorem mass_split (h : J ⊆ I) : mass (I \ J) + mass J = mass I := sum_sdiff h

theorem cost_split (I J : Col n) : cost (I \ J) + cost (I ∩ J) = cost I := by
  rw [← cost_union (disjoint_sdiff_inter I J),Finset.sdiff_union_inter]

namespace Fault
variable (q : Fault I H)

def pool := q.T ∪ q.V

theorem disjoint : Disjoint q.T q.V :=
  disjoint_left.mpr fun a h h' => (q.small a h').not_ge (q.large a h)

theorem rest : q.pool \ q.T = q.V := by
  ext i
  simp only [pool,mem_sdiff,mem_union]
  have h : i ∈ q.T → i ∉ q.V := fun hi => disjoint_left.mp q.disjoint hi
  tauto

theorem source : q.T ∈ q.pool.powerset := mem_powerset.mpr subset_union_left

theorem sizes :
    q.A.card + q.T.card = I.card ∧ q.B.card + q.V.card = H.card ∧
      q.T.card + q.V.card = q.pool.card := by
  rw [← card_union_of_disjoint q.dA,← card_union_of_disjoint q.dB,
    ← card_union_of_disjoint q.disjoint,q.left,q.right]
  exact ⟨rfl,rfl,rfl⟩

theorem taller : I.card < q.pool.card := by
  have := q.sizes
  have := q.excess
  omega

theorem overflow (h : H.card ≤ I.card) : q.A.card+q.B.card < q.pool.card := by
  obtain ⟨_,_,_⟩ := q.sizes
  have := q.taller
  omega

theorem weights : mass q.A + mass q.B + mass q.pool = mass I + mass H := by
  rw [pool,mass_union q.disjoint,← congrArg mass q.left,← congrArg mass q.right,mass_union q.dA,mass_union q.dB]
  omega

theorem preserve (hj : J ∈ q.pool.powerset) (ha : Disjoint q.A J)
    (hb : Disjoint q.B (q.pool \ J)) :
    mass (q.A ∪ J) + mass (q.B ∪ (q.pool \ J)) = mass I + mass H := by
  rw [mass_union ha,mass_union hb,← q.weights]
  have := mass_split (mem_powerset.mp hj)
  omega

theorem cheaper (hj : J ∈ q.pool.powerset) (ha : Disjoint q.A J)
    (hc : (q.A ∪ J).card = I.card) (hne : J ≠ q.T) :
    cost (q.A ∪ J) < cost I := by
  rw [card_union_of_disjoint ha] at hc
  have hh : J.card = q.T.card := by have := q.sizes; omega
  have hn : (J \ q.T).Nonempty := nonempty_iff_ne_empty.mpr fun h =>
    hne (eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h) hh.ge)
  have hs : cost (J \ q.T) < (J \ q.T).card * q.threshold := by
    have he : ∑ _i ∈ J \ q.T, q.threshold = (J \ q.T).card * q.threshold := by simp
    rw [← he]
    apply sum_lt_sum_of_nonempty hn
    intro i hi
    obtain ⟨hi,ht⟩ := mem_sdiff.mp hi
    exact q.small i ((mem_union.mp (mem_powerset.mp hj hi)).resolve_left ht)
  have hl : (q.T \ J).card * q.threshold ≤ cost (q.T \ J) := by
    have he : ∑ _i ∈ q.T \ J, q.threshold = (q.T \ J).card * q.threshold := by simp
    rw [← he]
    exact sum_le_sum fun a h => q.large a (mem_sdiff.mp h).1
  have hd : (J \ q.T).card = (q.T \ J).card := by
    have h1 := card_sdiff_add_card_inter J q.T
    have h2 := card_sdiff_add_card_inter q.T J
    rw [inter_comm q.T J] at h2
    omega
  rw [hd] at hs
  have h1 := cost_split J q.T
  have h2 := cost_split q.T J
  rw [inter_comm q.T J] at h2
  rw [cost_union ha,← congrArg cost q.left,cost_union q.dA]
  omega

end Fault
end
end PhaseTwo.ManuscriptLate.Minors
