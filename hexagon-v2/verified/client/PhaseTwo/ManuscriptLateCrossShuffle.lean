import PhaseTwo.ManuscriptLateShuffle

/-! # Proposition 12.1, shuffling between successive minors

Expand the two determinants along their fixed columns. Summing over
partitions of the moving letters gives a single larger determinant.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass

variable (Z : Matrix α α R) [CharP R 2] (hz : Z.transpose = Z)

include hz in
theorem symmetric (I H : Finset α) : minor Z I H = minor Z H I := by
  rw [transpose,hz]

include hz in
theorem block_expand (A T I : Finset α) : block Z A T I ∅ =
    ∑ X ∈ I.powerset, minor Z A X * minor Z (I \ X) T := by
  rw [block,cut_apply,ite_eq_left (disjoint_empty_right _),union_empty,product]
  apply sum_congr rfl
  intro X _
  rw [symmetric Z hz (I \ X) T]
  rfl

omit [CharP R 2] in
theorem block_product (I H U : Finset α) :
    block Z I H U ∅ = ∑ T ∈ U.powerset, minor Z I T * minor Z H (U \ T) := by
  rw [block,cut_apply,ite_eq_left (disjoint_empty_right _),union_empty,product]
  rfl

include hz in
theorem cross_shuffle (I H A B U : Finset α) :
    (∑ T ∈ U.powerset, block Z A T I ∅ * block Z B (U \ T) H ∅) =
      ∑ X ∈ I.powerset, ∑ Y ∈ H.powerset,
        (minor Z A X * minor Z B Y) * block Z (I \ X) (H \ Y) U ∅ := by
  simp only [block_expand Z hz,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  rw [symmetric Z hz (U \ T),mul_mul_mul_comm]

end
end PhaseTwo.ManuscriptLate.Minors
