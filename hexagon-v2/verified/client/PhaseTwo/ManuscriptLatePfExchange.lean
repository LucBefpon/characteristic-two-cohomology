import PhaseTwo.ManuscriptLatePfShuffle

/-! # Proposition 12.1, complementary divided contractions -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}

structure MatrixRelations (P : Mat n R) (v : Letter n → R) : Prop where
  alt : Alternating P
  vec : (P * sympJ R n).mulVec v = 0
  mat : P * sympJ R n * P = 0
  scalar : ∀ j, 1 ≤ j → j ≤ n → Pf.scalar P j = 0

def partialSum (S : Finset (Fin n)) (X : Grass (Letter n) R) :=
  ∑ A ∈ S.powerset, cut (pairs A) X

theorem partial_empty (X : Grass (Letter n) R) :
    partialSum ∅ X = X := by simp [partialSum,pairs_empty,cut_empty]

theorem partial_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (X : Grass (Letter n) R) :
    partialSum (insert i S) X =
      partialSum S X + lower (e i) (lower (f i) (partialSum S X)) := by
  rw [partialSum,sum_powerset_insert hi,partialSum,lower_sum,lower_sum]
  congr 1
  refine sum_congr rfl fun A ha => ?_
  have hn : i ∉ A := fun h => hi (mem_powerset.mp ha h)
  rw [pairs_insert,cut_insert (by simp [idx_e,e_ne_f,hn]),cut_insert (by simp [idx_f,hn])]

theorem lower_twice (i : α) (X : Grass α R) : lower i (lower i X) = 0 := by
  ext s
  simp [lower_apply,Grass.zero]

theorem partial_remove {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (X : Grass (Letter n) R) [CharP R 2] :
    partialSum S X + lower (e i) (lower (f i) (partialSum S X)) = partialSum (S.erase i) X := by
  have hk := partial_insert (notMem_erase i S) X
  rw [insert_erase hi] at hk
  have he (Y : Grass (Letter n) R) :
      lower (f i) (lower (e i) (lower (f i) Y)) = 0 := by
    rw [show lower (e i) (lower (f i) Y) = cut {e i,f i} Y by
      rw [cut_insert (by simpa using e_ne_f i i),← insert_empty_eq,cut_insert (notMem_empty _),
        cut_empty]]
    exact lower_cut_zero (by simp) _
  rw [hk,lower_add,he,add_zero,add_assoc,Grass.add_self,add_zero]

variable [CharP R 2]

theorem MatrixRelations.all (h : MatrixRelations P v) (m : ℕ) :
    partialSum univ (slice m (extended P v)) = slice m (extended P v) := by
  rw [partialSum,sum_powerset,sum_eq_single_of_mem 0 (by simp)]
  · exact contract_zero _
  intro j hj hn
  have hl := mem_range.mp hj
  rw [card_univ,Fintype.card_fin] at hl
  have hz := extended_contractions h.alt h.mat h.vec j
  rw [h.scalar j (by omega) (by omega),zero_C] at hz
  ext I
  simp only [Grass.sum,cut_apply,slice_apply]
  by_cases hc : 2*j + I.card = m
  · rw [← hz,contract,Grass.sum]
    refine sum_congr rfl fun A ha => ?_
    rw [cut_apply]
    by_cases hd : Disjoint (pairs A) I
    · rw [ite_eq_left hd,ite_eq_left hd,card_union_of_disjoint hd,pairs_card,mem_subsets.mp ha,
        ite_eq_left hc]
    rw [ite_eq_right hd,ite_eq_right hd]
  rw [Grass.zero]
  refine sum_eq_zero fun A ha => ?_
  split
  · rename_i hd
    rw [card_union_of_disjoint hd,pairs_card,mem_subsets.mp ha,ite_eq_right hc]
  rfl

theorem MatrixRelations.complement (h : MatrixRelations P v) (m : ℕ) (S : Finset (Fin n)) :
    partialSum S (slice m (extended P v)) = partialSum Sᶜ (slice m (extended P v)) := by
  induction S using Finset.induction_on with
  | empty => rw [partial_empty,compl_empty,h.all]
  | insert i S hi ih =>
    rw [partial_insert hi,ih,compl_insert,partial_remove (mem_compl.mpr hi)]

end
end PhaseTwo.ManuscriptLate.Pf
