import PhaseTwo.ManuscriptLateCauchyBinet
import PhaseTwo.ManuscriptLateSymplecticRank

/-! # Proposition 12.1, Gram matrices on isotropic frames -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}

theorem diagonal_rows [Fintype α] (d : α → R) (Y : Matrix α β R)
    (I : Finset α) (H : Finset β) :
    minor (Matrix.diagonal d * Y) I H = (∏ i ∈ I, d i) * minor Y I H := by
  induction I using Finset.induction_on generalizing H with
  | empty => rw [minor_empty,prod_empty,one_mul,minor_empty]
  | insert i I hi ih =>
    rw [minor_insert _ _ _ hi,minor_insert _ _ _ hi,prod_insert hi,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.diagonal_mul,ih]
    ring

def gram (Y : Matrix (Letter n) (Fin n) R) (d : Fin n → R) :=
  Y * (Matrix.diagonal d * Y.transpose)

theorem gram_transpose (Y : Matrix (Letter n) (Fin n) R) (d : Fin n → R) :
    (gram Y d).transpose = gram Y d := by
  simp [gram,Matrix.transpose_mul,Matrix.mul_assoc]

theorem gram_isotropic (Y : Matrix (Letter n) (Fin n) R) (d : Fin n → R)
    (hy : Y.transpose * sympJ R n * Y = 0) :
    gram Y d * sympJ R n * gram Y d = 0 := by
  unfold gram
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Y.transpose,
    ← Matrix.mul_assoc (Y.transpose * sympJ R n),hy,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]

variable [CharP R 2]

theorem gram_minor (Y : Matrix (Letter n) (Fin n) R) (d : Fin n → R) (I H : Col n) :
    minor (gram Y d) I H =
      ∑ J : Finset (Fin n), minor Y I J * ((∏ j ∈ J, d j) * minor Y H J) := by
  rw [gram,cauchy_binet]
  exact sum_congr rfl fun _ _ => by rw [diagonal_rows,transpose Y H]

theorem gram_cut (Y : Matrix (Letter n) (Fin n) R) (d : Fin n → R)
    (hd : ∀ i, r ≤ i.val → d i = 0) : Cut r (gram Y d) := by
  intro I H hi
  rw [gram_minor]
  apply sum_eq_zero
  intro J _
  by_cases hc : I.card = J.card
  case neg => rw [minor_wrong _ _ _ hc,zero_mul]
  have hh : ¬ J ⊆ front n r := fun h =>
    hi.not_ge (hc.symm ▸ (card_le_card h).trans (front_le n r))
  obtain ⟨i,hi,hout⟩ := Finset.not_subset.mp hh
  rw [prod_eq_zero hi (hd i (le_of_not_gt (mt mem_front.mpr hout))),zero_mul,mul_zero]

end
end PhaseTwo.ManuscriptLate.Minors
