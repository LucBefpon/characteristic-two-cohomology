import PhaseTwo.ManuscriptLateSOBasis
import PhaseTwo.ManuscriptLateSpOrbitMatrix

/-! # Corollary 12.4, orthogonal transformations stabilizing the second Lagrangian -/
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

def parabolic (A B C : Small n R) : Mat n R :=
  E n R * (A * (E n R).transpose) +
    F n R * (B * (C * (E n R).transpose + (F n R).transpose))

theorem parabolic_top (A B C : Small n R) :
    (E n R).transpose * parabolic A B C = A * (E n R).transpose := by
  rw [parabolic,Matrix.mul_add,← Matrix.mul_assoc,ee,Matrix.one_mul,
    ← Matrix.mul_assoc,ef,Matrix.zero_mul,add_zero]

theorem parabolic_low (A B C : Small n R) :
    (F n R).transpose * parabolic A B C = B * (C * (E n R).transpose + (F n R).transpose) := by
  rw [parabolic,Matrix.mul_add,← Matrix.mul_assoc,fe,Matrix.zero_mul,
    ← Matrix.mul_assoc,ff,Matrix.one_mul,zero_add]

theorem parabolic_one (n : ℕ) (R : Type) [CommRing R] :
    parabolic (1 : Small n R) 1 0 = 1 := by
  rw [parabolic,Matrix.one_mul,Matrix.zero_mul,zero_add,Matrix.one_mul,split_id]

variable [CharP R 2]

theorem parabolic_symp (h : A.transpose * B = 1) (hc : C.transpose = C) :
    (parabolic A B C).transpose * sympJ R n * parabolic A B C = sympJ R n := by
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at ht
  rw [on_columns,parabolic_top,parabolic_low,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_transpose,hc,Matrix.mul_assoc,← Matrix.mul_assoc A.transpose,h,Matrix.one_mul,
    Matrix.mul_assoc _ B.transpose,← Matrix.mul_assoc B.transpose,ht,Matrix.one_mul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_assoc (E n R) C,add_add_add_comm,Sp.twice,zero_add,j_split]

theorem diagonal_quad (hc : C.transpose = C) (hd : ∀ i, C i i = s i ^ 2) (x : Fin n → R) :
    x ⬝ᵥ C.mulVec x = (s ⬝ᵥ x)^2 := by
  change (∑ i, x i * ∑ j, C i j * x j) = _
  let f (i j : Fin n) := x i * (C i j * x j)
  have he (i j) : f i j = f j i := by
    have hh : C j i = C i j := congrArg (fun M => M i j) hc
    unfold f
    rw [hh]
    ring
  simp only [mul_sum]
  rw [Pf.sum_diag univ f he,← frobenius_def,dotProduct,map_sum]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [frobenius_def,hd]
  ring

theorem parabolic_quad (h : A.transpose * B = 1) (hc : C.transpose = C)
    (hd : ∀ i, C i i = s i ^ 2) (x : Vec n R) :
    quad ((parabolic A B C).mulVec x) = quad x + ((E n R).mulVec s ⬝ᵥ x)^2 := by
  have hp (a b : Fin n → R) : A.mulVec a ⬝ᵥ B.mulVec b = a ⬝ᵥ b := by
    rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec,h,Matrix.one_mulVec,dotProduct_comm]
  rw [quad_split,quad_split,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,parabolic_top,parabolic_low,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hp,Matrix.add_mulVec,← Matrix.mulVec_mulVec,
    dotProduct_add,diagonal_quad hc hd,add_comm]
  congr 2
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

end
end PhaseTwo.ManuscriptLate.SO
