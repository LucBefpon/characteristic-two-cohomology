import PhaseTwo.ManuscriptLateSOFrames

/-! # Corollary 12.4, changing the isotropic frame without changing the alternating tensor -/
namespace PhaseTwo.ManuscriptLate.SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select)
variable {A B C : Small n R} {s : Fin n → R}

def transvection (A : Small n K) (t : Fin n → K) (c : K) : Small n K :=
  1 + c • Matrix.vecMulVec (A.mulVec t) t

theorem rank_one (u v x : Fin n → K) :
    (Matrix.vecMulVec u v).mulVec x = (v ⬝ᵥ x) • u := by
  rw [Matrix.vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem transvection_action (A : Small n K) (t : Fin n → K) (c : K) (x : Fin n → K) :
    (transvection A t c).mulVec x = x + (c * (t ⬝ᵥ x)) • A.mulVec t := by
  rw [transvection,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,rank_one,mul_smul]

theorem pair_symm {A : Small n K} (h : A.transpose = A) (x y : Fin n → K) :
    x ⬝ᵥ A.mulVec y = A.mulVec x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,h]

theorem small_symm {A : Small n K} (ha : Alternating A) : A.transpose = A :=
  Matrix.ext fun i j => ha.symm j i

theorem transvection_dual {A : Small n K} (ha : Alternating A)
    (t : Fin n → K) (c : K) (x : Fin n → K) :
    (transvection A t c).transpose.mulVec x = x + (c * (t ⬝ᵥ A.mulVec x)) • t := by
  rw [transvection,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
    Matrix.transpose_vecMulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,rank_one,
    pair_symm (small_symm ha),mul_smul]

variable [CharP K 2] {A : Small n K}

theorem null_small (ha : Alternating A) (x : Fin n → K) : x ⬝ᵥ A.mulVec x = 0 := by
  have h := diagonal_quad (small_symm ha) (s := 0)
    (fun i => by rw [ha.diag,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)]) x
  rwa [zero_dotProduct,zero_pow (by decide : 2 ≠ 0)] at h

theorem transvection_self (ha : Alternating A) (t : Fin n → K) (c : K) :
    transvection A t c * transvection A t c = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,transvection_action,transvection_action,dotProduct_add,
    dotProduct_smul,null_small ha,smul_zero,add_zero,add_assoc,← add_smul,
    CharTwo.add_self_eq_zero,zero_smul,add_zero,Matrix.one_mulVec]

theorem transvection_pair (ha : Alternating A) (t : Fin n → K) (c : K) :
    transvection A t c * A * (transvection A t c).transpose = A := by
  let U := transvection A t c
  have h : A * U.transpose = U * A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    unfold U
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,transvection_action,transvection_dual ha,
      Matrix.mulVec_add,Matrix.mulVec_smul]
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,transvection_self ha,Matrix.one_mul]

theorem q_combination {Y : Rect n K} (hy : Y.transpose * sympJ K n * Y = 0)
    {u : Fin n → K} (hu : ∀ i, quad (Y.col i) = u i ^ 2) (t : Fin n → K) :
    quad (Y.mulVec t) = (u ⬝ᵥ t)^2 := by
  rw [quad_split,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have h := diagonal_quad (frame_symmetric hy)
    (fun i => (frame_quad Y i).trans (hu i)) t
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose] at h
  exact h

end
end PhaseTwo.ManuscriptLate.SO
