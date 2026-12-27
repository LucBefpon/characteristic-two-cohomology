import PhaseTwo.ManuscriptLateMinors

/-! # Proposition 12.1, Cauchy–Binet for the squarefree coefficients -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass

namespace Grass

theorem C_sum {δ : Type} (t : Finset δ) (h : δ → R) :
    C (α := α) (∑ i ∈ t, h i) = ∑ i ∈ t, C (h i) := by
  ext s
  simp only [C_apply,Grass.sum]
  split <;> simp

theorem line_sum {δ : Type} (t : Finset δ) (h : δ → α → R) :
    line (fun a => ∑ i ∈ t, h i a) = ∑ i ∈ t, line (h i) := by
  ext s
  simp only [line_apply,Grass.sum]
  split
  · rw [sum_comm]
  simp

theorem line_mul (a : R) (h : α → R) :
    line (fun i => a * h i) = C a * line h := by
  ext s
  rw [C_mul,line_apply,line_apply]
  split
  · rw [mul_sum]
  simp

end Grass

variable [Fintype β]

theorem relabel (g : β → Finset β → R) :
    (∑ i : β, ∑ J : Finset β, if i ∈ J then 0 else g i J) =
    ∑ J : Finset β, ∑ i ∈ J, g i (J.erase i) := by
  have h (i : β) : (∑ J : Finset β, if i ∈ J then 0 else g i J) =
      ∑ J : Finset β, if i ∈ J then g i (J.erase i) else 0 := by
    rw [show (∑ J : Finset β, if i ∈ J then 0 else g i J) =
        ∑ J : Finset β, if i ∉ J then g i J else 0 from sum_congr rfl (fun J _ => by
          by_cases hj : i ∈ J <;> simp [hj])]
    rw [← sum_filter,← sum_filter]
    refine sum_bij' (fun J _ => insert i J) (fun J _ => J.erase i) ?_ ?_ ?_ ?_ ?_
    · intro J _
      simp
    · intro J _
      simp
    · exact fun _ hJ => erase_insert (mem_filter.mp hJ).2
    · exact fun _ hJ => insert_erase (mem_filter.mp hJ).2
    intro J hJ
    rw [erase_insert (mem_filter.mp hJ).2]
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro J _
  rw [← sum_filter]
  simp

variable (Y : Matrix α β R) (W : Matrix β γ R)

omit [DecidableEq α] [DecidableEq β] in
theorem line_product (i : α) : line ((Y * W) i) = ∑ j, C (Y i j) * line (W j) := by
  have h : (Y*W) i = fun a => ∑ j, Y i j * W j a := rfl
  rw [h,line_sum]
  exact sum_congr rfl fun _ _ => line_mul _ _

variable [CharP R 2]

theorem rows_product (I : Finset α) :
    rows (Y*W) I = ∑ J : Finset β, C (minor Y I J) * rows W J := by
  induction I using Finset.induction_on with
  | empty =>
    rw [rows_empty,sum_eq_single ∅]
    · rw [minor_empty,ite_eq_left rfl,rows_empty,mul_one]
      rfl
    · intro J _ hJ
      ext s
      rw [C_mul,minor_empty,ite_eq_right hJ,zero_mul,Grass.zero]
    exact fun h => (h (mem_univ _)).elim
  | insert i I hi ih =>
    rw [rows_insert _ _ hi,line_product,ih,sum_mul]
    ext H
    let g (j : β) (J : Finset β) := Y i j * minor Y I J * minor W (insert j J) H
    have h (j : β) (J : Finset β) :
        (C (Y i j) * line (W j) * (C (minor Y I J) * rows W J)).atSet H =
          if j ∈ J then 0 else g j J := by
      rw [mul_mul_mul_comm,C_C,C_mul]
      by_cases hj : j ∈ J
      · have he : line (W j) * rows W J = 0 := by
          rw [← insert_erase hj,rows_insert _ _ (notMem_erase _ _),← mul_assoc,line_square,zero_mul]
        rw [he,Grass.zero,mul_zero,ite_eq_left hj]
      unfold g minor
      rw [ite_eq_right hj,rows_insert _ _ hj]
    simp only [mul_sum,Grass.sum,h]
    rw [relabel g]
    apply sum_congr rfl
    intro J _
    rw [C_mul,minor_insert _ _ _ hi,sum_mul]
    exact sum_congr rfl fun j hj => by unfold g; rw [insert_erase hj]; rfl

theorem cauchy_binet (I : Finset α) (H : Finset γ) :
    minor (Y*W) I H = ∑ J : Finset β, minor Y I J * minor W J H := by
  rw [minor,rows_product,Grass.sum]
  exact sum_congr rfl fun _ _ => C_mul _ _ _

end
end PhaseTwo.ManuscriptLate.Minors
