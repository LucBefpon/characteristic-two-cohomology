import PhaseTwo.ManuscriptLatePfContractions

/-! # Corollary 12.2, scalar multiplication and cutoff

Apply the contractions at a union of hyperbolic pairs. Count the
ways a selected subset occurs in a larger one, then use the binary
and inclusion-exclusion arguments on these actual coefficients.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}

theorem pairs_union (A B : Finset (Fin n)) : pairs (A ∪ B) = pairs A ∪ pairs B := by
  ext
  simp

theorem pairs_disjoint (A B : Finset (Fin n)) :
    Disjoint (pairs A) (pairs B) ↔ Disjoint A B := by
  simp only [disjoint_left,mem_pairs]
  exact ⟨fun h i hi hj => h (a := e i) (by rwa [idx_e]) (by rwa [idx_e]),fun h _ ha => h ha⟩

variable [CharP R 2]

theorem upper (h : Alternating P) (hp : P * sympJ R n * P = 0)
    (A : Finset (Fin n)) (b : ℕ) :
    (∑ B ∈ subsets n (A.card+b), if A ⊆ B then (vector P).atSet (pairs B) else 0) =
      (vector P).atSet (pairs A) * scalar P b := by
  have hh := congrArg (fun W => W.atSet (pairs A)) (contractions h hp b)
  simp only [contract,Grass.sum,cut_apply,C_mul,pairs_disjoint,← pairs_union] at hh
  rw [mul_comm _ (scalar P b),← hh,← sum_filter,← sum_filter]
  symm
  refine sum_bij' (fun B _ => B ∪ A) (fun T _ => T \ A) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hb,hd⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_subsets.mpr (by rw [card_union_of_disjoint hd,mem_subsets.mp hb,add_comm]),
      subset_union_right⟩
  · intro T hT
    obtain ⟨ht,ha⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_subsets.mpr (by
      have := card_sdiff_add_card_eq_card ha
      rw [mem_subsets.mp ht] at this
      omega),Finset.disjoint_sdiff.symm⟩
  · exact fun _ h => union_sdiff_cancel_right (mem_filter.mp h).2
  · exact fun _ h => sdiff_union_of_subset (mem_filter.mp h).2
  exact fun _ _ => rfl

theorem scalar_mul (h : Alternating P) (hp : P * sympJ R n * P = 0) (i j : ℕ) :
    scalar P i * scalar P j = (Nat.choose (i+j) i : R) * scalar P (i+j) := by
  have hu (A : Finset (Fin n)) (ha : A ∈ subsets n i) :
      (vector P).atSet (pairs A) * scalar P j =
        ∑ B ∈ subsets n (i+j), if A ⊆ B then (vector P).atSet (pairs B) else 0 := by
    rw [← upper h hp,mem_subsets.mp ha]
  conv_lhs => lhs; rw [scalar]
  rw [sum_mul,sum_congr rfl hu,sum_comm,scalar,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [← sum_filter]
  have he : (subsets n i).filter (· ⊆ B) = B.powersetCard i := by
    ext A
    simp [and_comm]
  rw [he,sum_const,card_powersetCard,mem_subsets.mp hB,nsmul_eq_mul]

theorem subset_filter (b : ℕ) :
    subsets n b = univ.filter (fun A : Finset (Fin n) => A.card = b) := by ext; simp

theorem cutoff (K : Type) [Field K] [CharP K 2] [Algebra K R]
    (h : Alternating P) (hp : P * sympJ R n * P = 0) (s : ℕ) (hs : 1 ≤ s)
    (hn : n < 2*s-1) :
    scalar P s ∈ Ideal.span {x : R | ∃ j, 1 ≤ j ∧ j < s ∧ x = scalar P j} := by
  apply cutoff_in_ideal (K := K) hs hn (fun A => (vector P).atSet (pairs A)) (scalar P)
  · rw [scalar,subset_filter]
  intro A ha
  have hu := upper h hp A (s-A.card)
  rw [Nat.add_sub_of_le ha,subset_filter,← sum_filter,filter_filter] at hu
  exact hu

theorem scalar_ideal (K : Type) [Field K] [CharP K 2] [Algebra K R]
    (h : Alternating P) (hp : P * sympJ R n * P = 0) :
    Ideal.span {x : R | ∃ k, 1 ≤ k ∧ k ≤ n ∧ x = scalar P k} =
      Ideal.span {x : R | ∃ r : ℕ, 2 * 2 ^ r ≤ n + 1 ∧ x = scalar P (2 ^ r)} :=
  minimal_scalar_relations_reduction (K := K) (scalar P) (scalar_zero P)
    (scalar_mul h hp) n (cutoff K h hp)
end
end PhaseTwo.ManuscriptLate.Pf
