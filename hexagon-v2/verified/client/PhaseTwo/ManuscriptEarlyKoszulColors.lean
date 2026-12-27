import PhaseTwo.ManuscriptEarlyKoszulCut
import PhaseTwo.ManuscriptEarlyKoszulShift

/-! # Coordinate ideals in a multigraded module -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

def Hit (S : Finset I) (a : D I) : Prop := ∃ i ∈ S, 0 < a i

def colors (M : Parts R B) (S : Finset I) : Parts R B :=
  restrict M (Hit S) (fun _ _ h ⟨i,hi,hp⟩ =>
    ⟨i,hi,add_pos_of_nonneg_of_pos (h i) hp⟩)

omit [Fintype I] [IsScalarTower K A B] in
theorem Parts.ext {N : Parts R B} (h : ∀ a, M a = N a) : M = N := by
  cases M;cases N
  congr
  exact funext h

omit [Fintype I] [IsScalarTower K A B] in
theorem colors_apply (M : Parts R B) (S : Finset I) (a : D I) :
    colors M S a = if Hit S a then M a else ⊥ := rfl

omit [Fintype I] in
theorem hit_single (i : I) (a : D I) : Hit {i} a ↔ 0 < a i := by simp [Hit]

omit [Fintype I] in
theorem hit_insert (i : I) (S : Finset I) (a : D I) :
    Hit (insert i S) a ↔ Hit {i} a ∨ Hit S a := by
  simp [Hit,or_and_right,exists_or]

omit [Fintype I] [IsScalarTower K A B] in
theorem colors_insert (M : Parts R B) (i : I) (S : Finset I) (a : D I) :
    colors M (insert i S) a = colors M {i} a ⊔ colors M S a := by
  simp only [colors_apply,hit_insert]
  by_cases h : Hit {i} a <;> by_cases h' : Hit S a <;> simp [h,h']

omit [Fintype I] [IsScalarTower K A B] in
theorem colors_inter (M : Parts R B) (i : I) (S : Finset I) (a : D I) :
    colors (colors M {i}) S a = colors M {i} a ⊓ colors M S a := by
  simp only [colors_apply]
  by_cases h : Hit {i} a <;> by_cases h' : Hit S a <;> simp [h,h']

omit [Fintype I] [IsScalarTower K A B] in
theorem colors_shift (M : Parts R B) {i : I} {S : Finset I} (hi : i ∉ S) :
    colors (M.shift (atom i) (atom_nonneg i)) S =
      (colors M S).shift (atom i) (atom_nonneg i) := by
  apply Parts.ext
  intro a
  have ha : Hit S (a-atom i) ↔ Hit S a := by
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    have hn : i ≠ j := fun h => hi (h ▸ hj)
    simp [atom,hn]
  rw [colors_apply]
  change _ = colors M S (a-atom i)
  rw [colors_apply,ha]
  rfl

omit [IsScalarTower K A B] in
theorem colors_all (M : Parts R B) : colors M Finset.univ = cut M 0 := by
  apply Parts.ext
  intro a
  by_cases h : 0 ≤ a
  · have ha : Hit Finset.univ a ↔ (0:ℤ) < size a := by
      constructor
      · rintro ⟨i,_,hi⟩
        exact hi.trans_le (size_bound h i)
      · intro hp
        obtain ⟨i,hi⟩ := decompose_degree h (by rintro rfl;simp at hp)
        exact ⟨i,Finset.mem_univ _,lt_of_lt_of_le (by simp [atom]) (hi i)⟩
    rw [colors_apply,ha]
    by_cases hp : (0:ℤ) < size a
    · rw [ite_eq_left hp,cut_eq (by omega)]
    · rw [ite_eq_right hp]
      exact (show cut M 0 a = ⊥ from ite_eq_right (by omega : ¬ (↑(0:ℕ):ℤ) < size a)).symm
  · have he : M a = ⊥ := eq_bot_iff.mpr fun _ hx => by rw [Submodule.mem_bot];exact Parts.of_neg hx h
    rw [colors_apply,he,ite_self]
    exact (eq_bot_iff.mpr ((cut_le M 0 a).trans he.le)).symm

end
end PhaseTwo.Manuscript.Koszul
