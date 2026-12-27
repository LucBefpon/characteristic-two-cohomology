import PhaseTwo.ManuscriptLateSmallTwo

/-! # Corollary 12.4, primitive alternating tensors for Spin₅ -/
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

set_option maxHeartbeats 2700000 in
theorem derivative₅ [CharP R 2] (Z : M 2 R) (hs : Z.transpose = Z) (x : Space 2 false R) :
    five ((operator false (p₅ Z) (v₅ Z)).mulVec x) =
      Z * sympJ R 2 * five x + five x * (Z * sympJ R 2).transpose := by
  have h (i j) : Z j i = Z i j := congrArg (fun m : M 2 R => m i j) hs
  ext i j
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;>
    simp only [five,primitive,left,SO.operator_right,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.add_apply] <;>
    simp [p₅,v₅,body,primitive,J₄,Matrix.mulVec,dotProduct,sum_four,Fin.sum_univ_four,
      h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3] <;> ring_nf <;> simp

end
end PhaseTwo.ManuscriptLate.Small
