import PhaseTwo.ManuscriptLatePfPrincipal

/-! # Proposition 12.1, both matrix equations on the ordinary symmetric locus -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Z : Mat n R} {I H : Col n} [CharP R 2]

theorem squared_entry (Z : Mat n R) (i j : Letter n) :
    Z.map (frobenius R 2) i j = Z i j ^ 2 := rfl

theorem map_symp : (sympJ R n).map (frobenius R 2) = sympJ R n := by
  ext i j
  simp [sympJ,blockAlt,apply_ite (frobenius R 2)]

theorem diag_product (hs : Z.transpose = Z) (X : Mat n R) :
    (X * Z * X.transpose).diag = (X.map (frobenius R 2)).mulVec Z.diag := by
  funext i
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  let u (j k : Letter n) := X i k * Z k j * X i j
  have he (j k) : u j k = u k j := by
    have hk : Z j k = Z k j := congrArg (fun Y => Y k j) hs
    unfold u
    rw [hk]
    ring
  rw [sum_diag univ u he]
  change _ = ∑ j, X i j ^ 2 * Z j j
  refine sum_congr rfl fun j _ => ?_
  unfold u
  ring

theorem point_decompose (Z : Mat n R) :
    pointP Z = Z.map (frobenius R 2) + Matrix.vecMulVec Z.diag Z.diag := rfl

theorem diag_isotropic (hs : Z.transpose = Z) (hz : Z * sympJ R n * Z = 0) :
    (Z.map (frobenius R 2) * sympJ R n).mulVec Z.diag = 0 := by
  have hd := diag_product hs (Z * sympJ R n)
  rw [hz,zero_mul,Matrix.map_mul,map_symp] at hd
  exact hd.symm

theorem point_vector (hs : Z.transpose = Z) (hz : Z * sympJ R n * Z = 0) :
    (pointP Z * sympJ R n).mulVec Z.diag = 0 := by
  rw [point_decompose,add_mul,Matrix.add_mulVec,diag_isotropic hs hz,zero_add]
  funext i
  rw [mul_vector,Pi.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  simp only [Matrix.vecMulVec_apply,mul_assoc]
  rw [mul_comm (Z.diag (f k)),CharTwo.add_self_eq_zero]

theorem square_J (hz : Z * sympJ R n * Z = 0) :
    Z.map (frobenius R 2) * sympJ R n * Z.map (frobenius R 2) = 0 := by
  ext i j
  rw [← eval_mat (frobenius R 2),hz,Matrix.zero_apply,map_zero]

theorem point_matrix (hs : Z.transpose = Z) (hz : Z * sympJ R n * Z = 0) :
    pointP Z * sympJ R n * pointP Z = 0 := by
  let B := Z.map (frobenius R 2)
  let W := Matrix.vecMulVec Z.diag Z.diag
  have he : B * sympJ R n * W = 0 := by
    unfold W B
    rw [Matrix.mul_vecMulVec,diag_isotropic hs hz]
    ext; simp
  have hf : W * sympJ R n * B = 0 := by
    have hh := congrArg Matrix.transpose he
    have hj : (sympJ R n).transpose = sympJ R n := Matrix.ext fun _ _ => j_symmetric _ _
    have hb : B.transpose = B := by unfold B; rw [← Matrix.transpose_map,hs]
    have hw : W.transpose = W := by ext; simp [W,Matrix.vecMulVec_apply,mul_comm]
    rwa [Matrix.transpose_mul,Matrix.transpose_mul,hj,hb,hw,← mul_assoc,Matrix.transpose_zero] at hh
  have hp : pointP Z * sympJ R n * W = 0 := by
    unfold W
    rw [Matrix.mul_vecMulVec,point_vector hs hz]
    ext; simp
  have hd : pointP Z = B + W := point_decompose Z
  conv_lhs => rhs; rw [hd]
  rw [mul_add,hp,add_zero,hd,add_mul,add_mul,hf,add_zero]
  exact square_J hz

end
end PhaseTwo.ManuscriptLate.Pf
