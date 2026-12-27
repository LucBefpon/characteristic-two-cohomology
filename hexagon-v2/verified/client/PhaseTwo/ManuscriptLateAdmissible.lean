import PhaseTwo.ManuscriptLatePairExchange

/-! # Proposition 12.1, admissible columns

An inadmissible initial segment contains more full pairs than missing
pairs. Exchanging all of its full pairs therefore forces at least one
pair of higher index. We record this by an integer weight.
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

def front (n t : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < t

@[simp] theorem mem_front {i : Fin n} {t : ℕ} : i ∈ front n t ↔ i.val < t := by simp [front]

theorem front_le (n t : ℕ) : (front n t).card ≤ t := by
  have h : (front n t).image Fin.val ⊆ range t := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_front.mp hj)
  have hh := card_le_card h
  rwa [card_image_of_injective _ Fin.val_injective,card_range] at hh

def Admissible (I : Col n) : Prop := ∀ t, (I ∩ pairs (front n t)).card ≤ t

theorem Admissible.bound {I : Col n} (h : Admissible I) : I.card ≤ n := by
  have he : I ∩ pairs (front n n) = I := by
    ext a
    simp
  simpa only [he] using h n

def full (I : Col n) (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter fun i => e i ∈ I ∧ f i ∈ I

def absent (I : Col n) (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter fun i => e i ∉ I ∧ f i ∉ I

theorem full_sub (I : Col n) (s : Finset (Fin n)) : pairs (full I s) ⊆ I := by
  intro a ha
  obtain ⟨_,he,hf⟩ := mem_filter.mp (mem_pairs.mp ha)
  rcases letter a with h|h
  · exact h.symm ▸ he
  exact h.symm ▸ hf

theorem count (I : Col n) (s : Finset (Fin n)) :
    (I ∩ pairs s).card + (absent I s).card = s.card + (full I s).card := by
  induction s using Finset.induction_on with
  | empty => simp [absent,full,pairs_empty]
  | insert i s hi ih =>
    have he : e i ∉ pairs s := by simp [idx_e,hi]
    have hf : f i ∉ pairs s := by simp [idx_f,hi]
    have hae : i ∉ absent I s := fun h => hi (mem_filter.mp h).1
    have hfu : i ∉ full I s := fun h => hi (mem_filter.mp h).1
    unfold absent full at *
    rw [pairs_insert,card_insert_of_notMem hi,filter_insert,filter_insert]
    by_cases a : e i ∈ I <;> by_cases b : f i ∈ I <;>
      simp [a,b,he,hf,hae,hfu,e_ne_f,inter_insert_of_mem,inter_insert_of_notMem] <;> omega

def mass (I : Col n) : ℕ := ∑ a ∈ I, (2*n+1) ^ (idx a).val

theorem mass_union {I H : Col n} (h : Disjoint I H) :
    mass (I ∪ H) = mass I + mass H := sum_union h

theorem mass_lt {s : Finset (Fin n)} {t : ℕ} (h : s ⊆ front n t) :
    mass (pairs s) < (2*n+1)^t := by
  by_cases ht : t = 0
  · have hs : s = ∅ := eq_empty_of_forall_notMem fun _ hi => by
      have := mem_front.mp (h hi)
      omega
    simp [hs,pairs_empty,mass,ht]
  have hle : (pairs s).card ≤ 2*n := by simpa using card_le_univ (pairs s)
  have hpos : 0 < (2*n+1)^(t-1) := by positivity
  calc
    _ ≤ ∑ _a ∈ pairs s, (2*n+1)^(t-1) := by
      apply sum_le_sum
      intro a ha
      have hh := mem_front.mp (h (mem_pairs.mp ha))
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = (pairs s).card * (2*n+1)^(t-1) := by simp
    _ < (2*n+1) * (2*n+1)^(t-1) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]

theorem mass_ge {s : Finset (Fin n)} {t : ℕ} (h : ¬ s ⊆ front n t) :
    (2*n+1)^t ≤ mass (pairs s) := by
  obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp h
  have hm : e i ∈ pairs s := by simp [idx_e,hi]
  have he := single_le_sum (f := fun a : Letter n => (2*n+1) ^ (idx a).val)
    (fun _ _ => Nat.zero_le _) hm
  rw [idx_e] at he
  exact (Nat.pow_le_pow_right (by omega) (le_of_not_gt (mt mem_front.mpr hout))).trans he

end
end PhaseTwo.ManuscriptLate.Minors
