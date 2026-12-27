import PhaseTwo.ManuscriptLateSmall

/-! # Corollary 12.4, the tensor and symmetric matrix infinitesimal actions -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

theorem J₂ : sympJ R 1 = !![0,1;1,0] := by
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> rfl

theorem J₄ : sympJ R 2 = !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0] := by
  ext i j
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sum_two (u : Letter 1 → R) : ∑ i, u i = u 0 + u 1 := Fin.sum_univ_two u
theorem sum_four (u : Letter 2 → R) : ∑ i, u i = u 0 + u 1 + u 2 + u 3 :=
  Fin.sum_univ_four u

variable [CharP R 2]

theorem derivative₃ (Z : M 1 R) (hs : Z.transpose = Z) (x : Space 1 false R) :
    three ((operator false 0 (tri Z)).mulVec x) =
      Z * sympJ R 1 * three x + three x * (Z * sympJ R 1).transpose := by
  have h : Z 1 0 = Z 0 1 := congrArg (fun m : M 1 R => m 0 1) hs
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;>
    simp only [three,left,SO.operator_right,Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply] <;>
    simp [tri,J₂,Matrix.mulVec,dotProduct,sum_two,h] <;> ring_nf <;>
    simp

omit [CharP R 2] in
theorem derivative₄ (Z W : M 1 R) (hs : Z.transpose = Z) (ht : W.transpose = W)
    (x : Space 2 true R) :
    four ((operator true (p₄ Z W) 0).mulVec x) =
      Z * sympJ R 1 * four x + four x * (W * sympJ R 1).transpose := by
  have h : Z 1 0 = Z 0 1 := congrArg (fun m : M 1 R => m 0 1) hs
  have k : W 1 0 = W 0 1 := congrArg (fun m : M 1 R => m 0 1) ht
  ext i j
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;>
    simp only [four,left,Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply] <;>
    simp [p₄,body,primitive,J₂,J₄,Matrix.mulVec,dotProduct,sum_two,sum_four,Fin.sum_univ_four,h,k] <;> ring

end
end PhaseTwo.ManuscriptLate.Small
