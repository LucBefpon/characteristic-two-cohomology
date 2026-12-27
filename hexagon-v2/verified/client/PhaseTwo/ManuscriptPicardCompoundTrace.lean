import PhaseTwo.ManuscriptPicardCompoundMatrix

/-!
# Characteristic polynomial from the trace equations

Expand the determinant by multilinearity along rows. This avoids
Newton identities and any division by the exterior degree.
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

def mixed (M : Matrix ι ι R) (a b : R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of (s.piecewise (fun i => (a • M) i) (fun i => (b • (1 : Matrix ι ι R)) i))

theorem mixed_det (M : Matrix ι ι R) (a b : R) (s : Finset ι) :
    (mixed M a b s).det = (a^s.card * b^(Fintype.card ι - s.card)) *
      (M.submatrix ((↑) : ↥s → ι) ((↑) : ↥s → ι)).det := by
  let e := Equiv.sumCompl (fun i => i ∈ s)
  have he : (mixed M a b s).submatrix e e =
      fromBlocks (a • M.submatrix ((↑) : ↥s → ι) ((↑) : ↥s → ι))
        ((a • M).submatrix ((↑) : ↥s → ι) ((↑) : {i // i ∉ s} → ι))
        0 (b • (1 : Matrix {i // i ∉ s} {i // i ∉ s} R)) := by
    ext i j
    cases i with
    | inl i =>
      cases j <;> simp only [submatrix_apply,e,sumCompl_apply_inl,sumCompl_apply_inr,mixed,
        of_apply,piecewise_eq_of_mem _ _ _ i.property,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.smul_apply]
    | inr i =>
      cases j with
      | inl j =>
        have hn : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
        simp [e,mixed,Finset.piecewise,i.property,hn]
      | inr j =>
        simp [e,mixed,Finset.piecewise,i.property,Matrix.one_apply,Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₂₁,det_smul,det_smul,
    det_one,mul_one,Fintype.card_subtype_compl,Fintype.card_coe]
  ring

theorem determinant (M : Matrix ι ι R) (a b : R) :
    (a • M + b • (1 : Matrix ι ι R)).det =
    ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (a^k * b^(Fintype.card ι - k)) * (matrix k M).trace := by
  have he : (a • M + b • (1 : Matrix ι ι R)).det = ∑ s, (mixed M a b s).det :=
    Matrix.detRowAlternating.toMultilinearMap.map_add_univ (fun i => (a • M) i)
      (fun i => (b • (1 : Matrix ι ι R)) i)
  rw [he,← sum_fiberwise_of_maps_to (g := fun s : Finset ι => s.card)
    (t := Finset.range (Fintype.card ι + 1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le s.card_le_univ))]
  apply sum_congr rfl
  intro k _
  rw [sum_subtype _ (p := fun s : Finset ι => s.card = k) (by simp),Matrix.trace,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [mixed_det,Matrix.diag_apply,diag,s.property]

theorem characteristic (M : Matrix ι ι R) :
    M.charmatrix = (-1 : R[X]) • M.map C + (X : R[X]) • (1 : Matrix ι ι R[X]) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [sub_eq_add_neg,add_comm]
  simp [h]

theorem nilpotent (M : Matrix ι ι R)
    (h : ∀ k : ℕ, (matrix k M).trace = (Fintype.card (Index ι k) : R)) :
    IsNilpotent (M-1) := by
  have he : M.charpoly = (1 : Matrix ι ι R).charpoly := by
    rw [Matrix.charpoly,Matrix.charpoly,characteristic,characteristic,determinant,determinant]
    apply sum_congr rfl
    intro k _
    rw [natural,natural,← AddMonoidHom.map_trace,← AddMonoidHom.map_trace,h,unit,Matrix.trace_one]
  have hn := M.aeval_self_charpoly
  rw [he,Matrix.charpoly_one,map_pow,map_sub,aeval_X,map_one] at hn
  exact ⟨_,hn⟩

end Compound

end PhaseTwo.ManuscriptPicard.Unipotent
