import PhaseTwo.ManuscriptLinearMinimalSparse
import PhaseTwo.ManuscriptLatePfTrace

/-! # Deleting one diagonal entry of the GLₙ matrix relation -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

theorem sum_diag [CharP R 2] (Y : Sq n R) :
    ∑ i, (Y^2) i i = (∑ i, Y i i)^2 := by
  have h := Pf.paired_sum (alternating Y)
  rw [Pf.first (alternating Y)] at h
  simp only [Pf.mul_matrix,pe,pee,pff,zero_mul,zero_add] at h
  simpa only [sq,Matrix.mul_apply] using h

/-- The trace equation allows any one diagonal square entry to be omitted. -/
theorem minimal_sufficient (b : Fin n) :
    LinearCone.ideal K n = generated K (retain b) := by
  let J := generated K (retain b)
  let Y := glGenMatrix K n
  have hs (s : ℕ) (h : Wanted n s) : glCharCoeff K n s ∈ J :=
    member (K := K) (F := retain b) (q := .coeff s h.bounds.1 h.bounds.2) h
  have ht : (∑ i, Y i i) ∈ J := by
    rw [← first Y (by have := b.isLt; omega)]
    exact hs 1 ⟨0,rfl,by have := b.isLt; omega⟩
  have hu : (∑ i, (Y^2) i i) ∈ J := by
    rw [sum_diag,sq]
    exact J.mul_mem_left _ ht
  have hv : (∑ i ∈ univ.erase b, (Y^2) i i) ∈ J :=
    J.sum_mem fun i hi =>
      member (K := K) (F := retain b) (q := .mat i i) (fun h => (mem_erase.mp hi).1 h.1)
  rw [← add_sum_erase _ _ (mem_univ b)] at hu
  have hd := J.sub_mem hu hv
  rw [add_sub_cancel_right] at hd
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (⟨i,j,rfl⟩|⟨s,h,rfl⟩)
    · by_cases h : i = b ∧ j = b
      · rw [h.1,h.2]
        exact hd
      exact member (K := K) (F := retain b) (q := .mat i j) h
    exact hs s h
  apply Ideal.span_le.mpr
  rintro _ ⟨q,hq,rfl⟩
  cases q with
  | mat i j => exact Ideal.subset_span (.inl ⟨i,j,rfl⟩)
  | coeff s _ _ => exact Ideal.subset_span (.inr ⟨s,hq,rfl⟩)

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
