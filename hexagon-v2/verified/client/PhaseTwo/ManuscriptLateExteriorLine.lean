import PhaseTwo.ManuscriptLateExterior

/-! # Proposition 12.1, multiplying and contracting a linear form -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
namespace Grass

def C (c : R) : Grass α R := fun a => if a = ∅ then c else 0

theorem C_apply (c : R) (s : Finset α) :
    (C c).atSet s = if s = ∅ then c else 0 := rfl

theorem C_mul (c : R) (x : Grass α R) (s : Finset α) :
    (C c * x).atSet s = c * x.atSet s := by simp [product,C_apply]

theorem C_C (c d : R) : (C (α := α) c) * C d = C (c*d) := by
  ext s
  simp [C_mul,C_apply]

def line (f : α → R) : Grass α R := fun s => if s.card = 1 then ∑ i ∈ s, f i else 0

omit [DecidableEq α] in
theorem line_apply (f : α → R) (s : Finset α) :
    (line f).atSet s = if s.card = 1 then ∑ i ∈ s, f i else 0 := rfl

theorem laplace (f : α → R) (x : Grass α R) (s : Finset α) :
    (line f * x).atSet s = ∑ i ∈ s, f i * x.atSet (s.erase i) := by
  rw [product]
  symm
  have hs : s.powerset.filter (fun t => t.card = 1) ⊆ s.powerset := filter_subset _ _
  refine Eq.trans ?_ (sum_subset hs ?_)
  · apply sum_bij (fun i _ => ({i} : Finset α))
    · intro i hi
      simp [hi]
    · intro i _ j _ hij
      simpa using hij
    · intro t ht
      obtain ⟨ht,hc⟩ := mem_filter.mp ht
      obtain ⟨a,rfl⟩ := card_eq_one.mp hc
      exact ⟨a,by simpa using ht,rfl⟩
    intro i _
    simp [line_apply,sdiff_singleton_eq_erase]
  intro t ht hn
  have hh : t.card ≠ 1 := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
  rw [line_apply,ite_eq_right hh,zero_mul]

def lower (i : α) (x : Grass α R) : Grass α R :=
  fun s => if i ∈ s then 0 else x.atSet (insert i s)

theorem lower_apply (i : α) (x : Grass α R) (s : Finset α) :
    (lower i x).atSet s = if i ∈ s then 0 else x.atSet (insert i s) := rfl

theorem lower_one (i : α) : lower i (1 : Grass α R) = 0 := by
  ext s
  simp [lower_apply,unit,zero]

theorem lower_sum {δ : Type} (i : α) (t : Finset δ) (f : δ → Grass α R) :
    lower i (∑ j ∈ t, f j) = ∑ j ∈ t, lower i (f j) := by
  ext s
  simp only [lower_apply,sum]
  split <;> simp

variable [CharP R 2]

theorem add_self (x : Grass α R) : x + x = 0 := by
  ext s
  rw [plus,CharTwo.add_self_eq_zero,zero]

theorem lower_line (i : α) (f : α → R) (x : Grass α R) :
    lower i (line f * x) = C (f i) * x + line f * lower i x := by
  ext s
  rw [lower_apply,plus,C_mul,laplace _ _ s]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,sum_eq_single_of_mem i hi,lower_apply,ite_eq_right (notMem_erase _ _),
      insert_erase hi,CharTwo.add_self_eq_zero]
    intro j _ hj
    rw [lower_apply,ite_eq_left (mem_erase.mpr ⟨Ne.symm hj,hi⟩),mul_zero]
  rw [ite_eq_right hi,laplace,sum_insert hi,erase_insert hi]
  congr 1
  apply sum_congr rfl
  intro j hj
  have h : i ≠ j := fun e => hi (e ▸ hj)
  rw [lower_apply,ite_eq_right (fun he => hi (mem_of_mem_erase he)),erase_insert_of_ne h]

theorem line_square (f : α → R) : line f * line f = 0 := by
  ext s
  rw [laplace,zero]
  by_cases hs : s.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
    simp [hij,Ne.symm hij,line_apply,mul_comm (f j),CharTwo.add_self_eq_zero]
  apply sum_eq_zero
  intro i hi
  have hh : (s.erase i).card ≠ 1 := by
    rw [card_erase_of_mem hi]
    omega
  rw [line_apply,ite_eq_right hh,mul_zero]

end Grass
end
end PhaseTwo.ManuscriptLate.Minors
