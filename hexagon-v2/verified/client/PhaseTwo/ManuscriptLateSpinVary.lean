import PhaseTwo.ManuscriptLateSpinShear

/-! # Corollary 12.4, first variation of the alternating tensor and the vector -/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite


theorem dot_form [CharP R 2] {A : Small n R} (h : A.transpose = A) (x : Fin n → R) :
    x ⬝ᵥ A.mulVec x = ∑ i, A i i * (x i)^2 := by
  change (∑ i, x i * ∑ j, A i j * x j) = _
  let u (i j : Fin n) := x i * (A i j * x j)
  have hu (i j) : u i j = u j i := by
    have he : A j i = A i j := congrArg (fun M => M i j) h
    unfold u
    rw [he]
    ring
  simp only [mul_sum]
  rw [Pf.sum_diag univ u hu]
  exact sum_congr rfl fun i _ => by unfold u;ring

theorem quad_form [CharP R 2] (g : Sp.Mat n R) (x : Fin n → R) :
    quad ((frames g).mulVec x) = ∑ i, quad ((frames g).col i) * (x i)^2 := by
  rw [quad_split,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have h := dot_form (frame_symmetric (iso g)) x
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose] at h
  simp_rw [frame_quad] at h
  exact h

theorem part_symm (r : ℕ) (Y : Rect n R) : (part r Y).transpose = part r Y := by
  rw [part,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    edge_symm,← Matrix.mul_assoc]

theorem part_alt [CharP R 2] (r : ℕ) (Y : Rect n R) : Alternating (part r Y) := by
  refine ⟨fun i j => congrArg (fun m => m j i) (part_symm r Y), fun i => ?_⟩
  rw [part,Matrix.mul_assoc]
  change Y i ⬝ᵥ (edge n r R).mulVec (Y i) = 0
  rw [dot_form (edge_symm _ _ _)]
  simp [edge_diag]

def along (r : ℕ) (Y : Rect n R) (i : Fin n) := Y.mulVec ((edge n r R).col i)

theorem part_mate (g : Sp.Mat n R) (r : ℕ) (i : Fin n) :
    (part r (frames g)).mulVec ((sympJ R n).mulVec ((mates g).col i)) =
      along r (frames g) i := by
  rw [part,← Matrix.mulVec_mulVec,dual_col,← Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  rfl

theorem part_along (g : Sp.Mat n R) (r : ℕ) (i : Fin n) :
    (part r (frames g)).mulVec ((sympJ R n).mulVec (along r (frames g) i)) = 0 := by
  rw [part,along,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (frames g).transpose,
    Matrix.mulVec_mulVec _ ((frames g).transpose * _),iso,Matrix.zero_mulVec,Matrix.mulVec_zero]

theorem vector_mate (g : Sp.Mat n R) (r : ℕ) (alt : Bool) (i : Fin n) :
    polar (vector r alt (frames g)) ((mates g).col i) = mark n r alt R i := by
  rw [polar,vector,dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dual_col]
  simp [dotProduct,Pi.single_apply,ite_mul]

theorem part_change (Y : Rect n R) (r : ℕ) (i : Fin n) (z : Vec n R) (c : R) :
    part r (Y + c • Matrix.vecMulVec z (Pi.single i 1)) =
      part r Y + c • wedge z (along r Y i) := by
  let T := Matrix.vecMulVec z (Pi.single i 1)
  have he (M : Rect n R) : M * edge n r R * T.transpose =
      Matrix.vecMulVec (along r M i) z := by
    rw [show T = _ from rfl,Matrix.transpose_vecMulVec,Matrix.mul_vecMulVec,
      ← Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
    rfl
  have hf : T * edge n r R * Y.transpose = Matrix.vecMulVec z (along r Y i) := by
    have hh := congrArg Matrix.transpose (he Y)
    rwa [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,edge_symm,
      Matrix.transpose_vecMulVec,← Matrix.mul_assoc] at hh
  have hg : T * edge n r R * T.transpose = 0 := by
    rw [he]
    ext a b
    simp [along,T,Matrix.vecMulVec_mulVec,dotProduct,Pi.single_apply,ite_mul,edge_diag]
  change part r (Y + c • T) = _
  rw [part,Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,he,hf,hg,smul_zero,smul_zero,add_zero,wedge,smul_add,add_assoc,add_comm (c • _)]
  rfl

theorem vector_change (Y : Rect n R) (r : ℕ) (alt : Bool) (i : Fin n) (z : Vec n R) (c : R) :
    vector r alt (Y + c • Matrix.vecMulVec z (Pi.single i 1)) =
      vector r alt Y + (c * mark n r alt R i) • z := by
  rw [vector,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,vector]
  ext a
  simp [dotProduct,Pi.single_apply,ite_mul]
  ring

end
end PhaseTwo.ManuscriptLate.Spin
