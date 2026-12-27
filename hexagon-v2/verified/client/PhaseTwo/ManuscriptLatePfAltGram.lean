import PhaseTwo.ManuscriptLatePfInvariants

/-! # Proposition 12.1, an alternating matrix on the isotropic frame

Take the entrywise square of the frame, then multiply column j by
its diagonal parameter. The Gram form becomes the identity plus the
all-ones matrix. The same rank bound survives in every characteristic-two
coefficient ring, including the odd case.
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
variable {Y : Rect n R} {I H : Col n}

def alternatingForm (n : ℕ) (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.vecMulVec 1 1

theorem alternatingForm_map (φ : R →+* S) :
    (alternatingForm n R).map φ = alternatingForm n S := by
  ext i j
  simp [alternatingForm,Matrix.one_apply,apply_ite φ]

variable [CharP R 2]

def weightedSquare (Y : Rect n R) (d : Fin n → R) :=
  Y.map (frobenius R 2) * Matrix.diagonal d

theorem gram_diag (Y : Rect n R) (d : Fin n → R) :
    (gram Y d).diag = (weightedSquare Y d).mulVec 1 := by
  funext i
  rw [Matrix.diag_apply,gram,Matrix.mul_apply]
  simp only [Matrix.diagonal_mul,Matrix.transpose_apply,weightedSquare,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,Matrix.mul_diagonal,
    Matrix.map_apply,frobenius_def]
  exact sum_congr rfl fun _ _ => by ring

theorem gram_square (Y : Rect n R) (d : Fin n → R) :
    (gram Y d).map (frobenius R 2) = weightedSquare Y d * (weightedSquare Y d).transpose := by
  ext i j
  rw [Matrix.map_apply,gram,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  simp only [Matrix.diagonal_mul,Matrix.transpose_apply,weightedSquare,Matrix.mul_diagonal,
    Matrix.map_apply,map_mul]
  rw [frobenius_def,frobenius_def,frobenius_def]
  ring

theorem gram_point (Y : Rect n R) (d : Fin n → R) :
    pointP (gram Y d) =
      weightedSquare Y d * alternatingForm n R * (weightedSquare Y d).transpose := by
  rw [point_decompose,gram_square,gram_diag,alternatingForm,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem weighted_cut (Y : Rect n R) (d : Fin n → R) (hd : ∀ i, r ≤ i.val → d i = 0) :
    Cut r (pointP (gram Y d)) := by
  intro I H hi
  rw [gram_point,Matrix.mul_assoc,weightedSquare,Matrix.mul_assoc,cauchy_binet]
  apply sum_eq_zero
  intro J _
  by_cases hc : I.card = J.card
  case neg => rw [minor_wrong _ _ _ hc,zero_mul]
  have hh : ¬ J ⊆ front n r := fun h =>
    hi.not_ge (hc.symm ▸ (card_le_card h).trans (front_le n r))
  obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp hh
  rw [diagonal_rows,prod_eq_zero hi (hd i (le_of_not_gt (mt mem_front.mpr hout))),zero_mul,mul_zero]

theorem witness_cut (K : Type) [Field K] [CharP K 2] (n r : ℕ) :
    Cut r (pointP (witness K n r)) :=
  weighted_cut _ _ (fun j hj => by simp [dimWeight,hj.not_gt])

end
end PhaseTwo.ManuscriptLate.Pf
