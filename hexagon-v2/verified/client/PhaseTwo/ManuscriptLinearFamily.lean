import PhaseTwo.ManuscriptLinearAdjugate
import PhaseTwo.ManuscriptLinearTableau

/-! # Section 12, a polynomial family of square-zero matrices -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


variable (Y : Sq n R) (d : Fin n → R)

def dualRows : Sq n R := Y.adjugate.submatrix Fin.rev id
def family : Sq n R := Y * (Matrix.diagonal d * dualRows Y)

theorem reversed (i j : Fin n) : (dualRows Y * Y) i j = (Y.det • (1 : Sq n R)) i.rev j := by
  rw [← Matrix.adjugate_mul]
  rfl

theorem family_square (h : ∀ i : Fin n, n/2 ≤ i.val → d i = 0) :
    family Y d * family Y d = 0 := by
  have hz : Matrix.diagonal d * (dualRows Y * Y) * Matrix.diagonal d = 0 := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,reversed,Matrix.smul_apply,Matrix.one_apply,
      Matrix.zero_apply]
    split
    · rename_i he
      subst j
      by_cases hi : n/2 ≤ i.val
      · rw [h _ hi,zero_mul,zero_mul]
      rw [h _ (show n/2 ≤ i.rev.val by rw [Fin.val_rev];omega),mul_zero]
    simp
  simp only [family,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (dualRows Y) Y,← Matrix.mul_assoc (Matrix.diagonal d) (dualRows Y * Y),
    ← Matrix.mul_assoc _ (Matrix.diagonal d),hz,Matrix.zero_mul,Matrix.mul_zero]

theorem rev_comp (h : r ≤ n) : ((front n r).image Fin.rev)ᶜ = front n (n-r) := by
  ext i
  have hm : i ∈ (front n r).image Fin.rev ↔ i.rev ∈ front n r := by
    refine ⟨fun ht => ?_,fun ht => mem_image.mpr ⟨i.rev,ht,Fin.rev_rev _⟩⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    rwa [Fin.rev_rev]
  rw [mem_compl,hm,mem_front,mem_front,Fin.val_rev]
  omega

variable [CharP R 2] [IsDomain R]

theorem dual_minor (hy : Y.det ≠ 0) (A J : Sets n) (ha : 0 < A.card) :
    minor (dualRows Y) A J =
      Y.det^(A.card-1) * minor Y Jᶜ (A.image Fin.rev)ᶜ := by
  have hr : Function.Injective (Fin.rev (n := n)) := Function.LeftInverse.injective Fin.rev_rev
  have hm := renumber Y.adjugate Fin.rev id hr Function.injective_id A J
  rw [image_id,complementary hy _ _ (by rw [card_image_of_injective _ hr];exact ha),
    card_image_of_injective _ hr] at hm
  exact hm.symm

def expansion (I J : Sets n) : R :=
  ∑ A : Sets n, minor Y I A * ((∏ a ∈ A, d a) * minor Y Jᶜ (A.image Fin.rev)ᶜ)

theorem family_minor (hy : Y.det ≠ 0) (I J : Sets n) (hi : 0 < I.card) :
    minor (family Y d) I J = expansion Y d I J * Y.det^(I.card-1) := by
  rw [family,cauchy_binet,expansion,sum_mul]
  apply sum_congr rfl
  intro A _
  by_cases he : I.card = A.card
  · rw [diagonal_rows,dual_minor Y hy A J (he ▸ hi),he]
    ring
  rw [minor_wrong _ _ _ he,zero_mul,zero_mul,zero_mul]

end
end PhaseTwo.ManuscriptLate.LinearCone
