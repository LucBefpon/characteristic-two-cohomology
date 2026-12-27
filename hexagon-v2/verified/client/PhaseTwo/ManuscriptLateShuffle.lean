import PhaseTwo.ManuscriptLateMinors
import PhaseTwo.ManuscriptLateExteriorCut

/-! # Proposition 12.1, shuffling entries of a symmetric minor

A split block carries the determinant of the two concatenated sides,
with zero for repetitions. The shuffle polynomial collects all ways of
distributing the extra letters between the two sides.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass

def block (Z : Matrix α β R) (A T : Finset α) (B V : Finset β) : R :=
  (cut B (rows Z A * rows Z T)).atSet V

variable [CharP R 2]

omit [CharP R 2] in
theorem block_of (Z : Matrix α β R) {A T : Finset α} {B V : Finset β}
    (h : Disjoint A T) (h' : Disjoint B V) :
    block Z A T B V = minor Z (A ∪ T) (B ∪ V) := by
  rw [block,cut_apply,ite_eq_left h']
  unfold minor rows
  rw [prod_union h]

theorem block_left (Z : Matrix α β R) {A T : Finset α} (B V : Finset β)
    (h : ¬ Disjoint A T) : block Z A T B V = 0 := by
  rw [block,repeat_rows _ _ h,cut_apply,Grass.zero,ite_self]

omit [CharP R 2] [DecidableEq α] in
theorem block_right (Z : Matrix α β R) (A T : Finset α) {B V : Finset β}
    (h : ¬ Disjoint B V) : block Z A T B V = 0 := by
  rw [block,cut_apply,ite_eq_right h]

theorem block_transpose (Z : Matrix α β R) (A T : Finset α) (B V : Finset β) :
    block Z A T B V = block Z.transpose B V A T := by
  by_cases ha : Disjoint A T
  case neg => rw [block_left _ _ _ ha,block_right _ _ _ ha]
  by_cases hb : Disjoint B V
  case neg => rw [block_left _ _ _ hb,block_right _ _ _ hb]
  rw [block_of _ ha hb,block_of _ hb ha,transpose]

variable (Z : Matrix α α R)

theorem block_symm (h : Z.transpose = Z) (A T B V : Finset α) :
    block Z A T B V = block Z B V A T := by
  rw [block_transpose,h]

variable [Fintype α]

def shuffle (Z : Matrix α α R) (A B : Finset α) : Grass α R :=
  assemble fun T => cut B (rows Z A * rows Z T)

omit [CharP R 2] in
theorem shuffle_apply (A B U : Finset α) :
    (shuffle Z A B).atSet U =
      ∑ T ∈ U.powerset, block Z A T B (U \ T) := assemble_apply _ _

theorem shuffle_symm (h : Z.transpose = Z) (A B : Finset α) : shuffle Z A B = shuffle Z B A := by
  ext s
  rw [shuffle_apply,shuffle_apply,split_comm s (fun t u => block Z A t B u)]
  exact sum_congr rfl fun _ _ => block_symm Z h _ _ _ _

theorem shuffle_insert (A B : Finset α) {i : α} (hi : i ∉ A) :
    shuffle Z (insert i A) B =
      (∑ j ∈ B, C (Z i j) * shuffle Z A (B.erase j)) + line (Z i) * shuffle Z A B := by
  simp only [shuffle,rows_insert _ _ hi,mul_assoc (line (Z i)),cut_line]
  rw [assemble_add,assemble_sum,assemble_mul]
  congr 1
  exact sum_congr rfl fun _ _ => assemble_mul _ _

theorem shuffle_empty (h : Z.transpose = Z) (U : Finset α) (hu : U.Nonempty) :
    (shuffle Z ∅ ∅).atSet U = 0 := by
  rw [shuffle_apply]
  apply sum_involution (fun t _ => U \ t)
  · intro t ht
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht),block_symm Z h ∅ t,CharTwo.add_self_eq_zero]
  · intro t _ _ he
    obtain ⟨a,ha⟩ := hu
    have hh : a ∈ U \ t ↔ a ∈ t := by rw [he]
    rw [mem_sdiff] at hh
    tauto
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)

theorem shuffle_zero (h : Z.transpose = Z) (A B U : Finset α)
    (hu : A.card + B.card < U.card) : (shuffle Z A B).atSet U = 0 := by
  rcases A.eq_empty_or_nonempty with ha|⟨i,hi⟩
  · subst A
    rcases B.eq_empty_or_nonempty with hb|⟨j,hj⟩
    · subst B
      exact shuffle_empty Z h _ (card_pos.mp (by simpa using hu))
    rw [shuffle_symm Z h]
    exact shuffle_zero h _ _ U (by omega)
  rw [← insert_erase hi,shuffle_insert _ _ _ (notMem_erase _ _),plus,Grass.sum,laplace]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [sum_eq_zero (s := U) (by
    intro j hj
    rw [shuffle_zero h (A.erase i) B (U.erase j) (by
      rw [card_erase_of_mem hi,card_erase_of_mem hj]
      have := card_pos.mpr ⟨i,hi⟩
      omega),mul_zero]),neg_zero]
  exact sum_eq_zero fun j _ => by
    rw [C_mul,shuffle_zero h (A.erase i) (B.erase j) U (by
      have hh : (B.erase j).card ≤ B.card := card_erase_le
      rw [card_erase_of_mem hi]
      omega),mul_zero]
termination_by (A.card+B.card,B.card)
decreasing_by
  all_goals simp_wf
  all_goals first
    | have := card_pos.mpr ⟨j,hj⟩; omega
    | have := card_pos.mpr ⟨i,hi⟩; have hh : (B.erase j).card ≤ B.card := card_erase_le; rw [card_erase_of_mem hi]; omega

end
end PhaseTwo.ManuscriptLate.Minors
