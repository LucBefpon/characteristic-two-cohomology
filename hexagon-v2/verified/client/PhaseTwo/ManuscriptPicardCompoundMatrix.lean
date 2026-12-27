import PhaseTwo.ManuscriptPicardCompound

/-!
# The exterior-power representations in coordinates

The compound matrix is multiplicative over every test algebra
and commutes with arbitrary base change.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Compound

open Matrix Finset Equiv

variable {R S ι : Type} [CommRing R] [CommRing S] {k : ℕ} [Fintype ι] [DecidableEq ι]

def matrix (k : ℕ) (M : Matrix ι ι R) : Matrix (Index ι k) (Index ι k) R :=
  Matrix.of (fun s t => (M.submatrix (pick s) (pick t)).det)

omit [Fintype ι] [DecidableEq ι] in
theorem entry (M : Matrix ι ι R) (s t : Index ι k) :
    matrix k M s t = (M.submatrix (pick s) (pick t)).det := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem natural (k : ℕ) (M : Matrix ι ι R) (f : R →+* S) :
    matrix k (M.map f) = (matrix k M).map f := by
  ext s t
  rw [Matrix.map_apply,entry,entry,f.map_det_submatrix]

theorem multiply (k : ℕ) (A B : Matrix ι ι R) :
    matrix k (A*B) = matrix k A * matrix k B := by
  ext s t
  rw [entry,Matrix.submatrix_mul A B _ id _ Function.bijective_id,binet,Matrix.mul_apply]
  rfl

omit [Fintype ι] in
theorem unit (k : ℕ) : matrix k (1 : Matrix ι ι R) = 1 := by
  ext s t
  rw [entry,Matrix.one_apply]
  split_ifs with he
  · subst t
    rw [Matrix.submatrix_one _ (pick_injective s),Matrix.det_one]
  have hs : ¬ s.val ⊆ t.val := fun h => he (Subtype.ext
    (eq_of_subset_of_card_le h (by rw [s.property,t.property])))
  obtain ⟨i,hi,hn⟩ := not_subset.mp hs
  obtain ⟨j,rfl⟩ := (mem_iff s i).mp hi
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro l
  rw [submatrix_apply,Matrix.one_apply,ite_eq_right]
  intro h
  exact hn ((mem_iff t _).mpr ⟨l,h.symm⟩)

omit [Fintype ι] in
theorem diag (M : Matrix ι ι R) (s : Index ι k) :
    matrix k M s s = (M.submatrix ((↑) : ↥s.val → ι) ((↑) : ↥s.val → ι)).det :=
  det_submatrix_equiv_self (order s) (M.submatrix Subtype.val Subtype.val)

end Compound

end PhaseTwo.ManuscriptPicard.Unipotent
