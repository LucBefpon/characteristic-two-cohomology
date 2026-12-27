import PhaseTwo.ManuscriptLatePfAltReduced

/-! # Corollary 12.4, minor cuts and the rank of a matrix -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}

open Submodule
variable [Fintype α] [Fintype β]

theorem basis_rows (Z : Matrix α β K) (k : ℕ) (h : Z.rank = k) :
    ∃ i : Fin k → α, Function.Injective i ∧ LinearIndependent K (Z.row ∘ i) := by
  rw [Matrix.rank_eq_finrank_span_row] at h
  subst k
  obtain ⟨f,hf,_,hi⟩ := exists_fun_fin_finrank_span_eq K (Set.range Z.row)
  choose i h using hf
  have he : Z.row ∘ i = f := funext h
  exact ⟨i,Function.Injective.of_comp (f := Z.row) (he.symm ▸ hi.injective),he.symm ▸ hi⟩

theorem maximum_minor (Z : Matrix α β K) :
    ∃ (i : Fin Z.rank → α) (j : Fin Z.rank → β),
      Function.Injective i ∧ Function.Injective j ∧ (Z.submatrix i j).det ≠ 0 := by
  obtain ⟨i,hi,hind⟩ := basis_rows Z _ rfl
  let Y := Z.submatrix i id
  have hy : Y.transpose.rank = Z.rank := by
    rw [Matrix.rank_transpose]
    exact (LinearIndependent.rank_matrix (M := Y) hind).trans (Fintype.card_fin _)
  obtain ⟨j,hj,hj'⟩ := basis_rows Y.transpose _ hy
  have hs : (Z.submatrix i j).transpose.mulVec.Surjective :=
    LinearIndependent.mulVec_surjective (M := (Z.submatrix i j).transpose) hj'
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp hs
  refine ⟨i,j,hi,hj,?_⟩
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

variable [CharP K 2]

theorem cut_iff (Z : Mat n K) : Cut r Z ↔ Z.rank ≤ r := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨i,j,hi,hj,hn⟩ := maximum_minor Z
    refine hn ?_
    rw [← determinant _ hi hj]
    exact h _ _ (by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]; exact hh)
  intro h I H hi
  by_cases hh : H.card = I.card
  case neg => exact minor_wrong _ _ _ (Ne.symm hh)
  let i := I.orderEmbOfFin rfl
  let j := H.orderEmbOfFin hh
  have he : minor Z I H = (Z.submatrix i j).det := by
    rw [← determinant _ i.injective j.injective]
    simp [i,j]
  rw [he]
  by_contra hn
  have hl := (Z.rank_submatrix_le i j).trans h
  rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hl
  exact hi.not_ge hl

end
end PhaseTwo.ManuscriptLate.SO
