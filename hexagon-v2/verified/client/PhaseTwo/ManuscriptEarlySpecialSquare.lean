import PhaseTwo.ManuscriptEarlySpecialTangent
import CharTwo.VertexMatrixConeJets
import CharTwo.TangentPoints

/-! # The involution attached to a square-zero matrix -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets Polynomial
variable [CharP K 2] {Y : MatrixN n K}

theorem involution (h : Y*Y = 0) : (1+Y)*(1+Y) = 1 := by
  rw [add_mul,one_mul,mul_add,mul_one,h,add_zero,add_assoc,CharTwo.twice K,add_zero]

omit [Field K] [CharP K 2] in
theorem det_one {R : Type} [CommRing R] [IsDomain R] [CharP R 2] {Z : MatrixN n R}
    (h : Z*Z = 1) : Z.det = 1 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have hz : (Z.det + 1)^2 = 0 := by
    rw [CharTwo.add_sq,sq,hd,one_pow,CharTwo.add_self_eq_zero]
  rw [← sub_eq_zero,CharTwo.sub_eq_add,eq_zero_of_pow_eq_zero hz]

def asInvolution (h : Y*Y = 0) : Mat n K := .mk (1+Y) (det_one (involution h))

theorem dual_det (h : Y*Y = 0) : (identityPlus Y).det = 1 := by
  let A : MatrixN n K[X] := (X : K[X]) • (C : K →+* K[X]).mapMatrix Y
  have hs : A * A = 0 := by
    dsimp only [A]
    rw [smul_mul_assoc,mul_smul_comm,← map_mul,h,map_zero,smul_zero,smul_zero]
  have he : (1+A)*(1+A) = 1 := by
    rw [add_mul,one_mul,mul_add,mul_one,hs,add_zero,add_assoc,CharTwo.twice K,add_zero]
  have hd := det_one he
  let f := (cut K 2 (B := K)).toRingHom
  have hm : f.mapMatrix (1 + A) = identityPlus Y := by
    rw [map_add,map_one,identityPlus]
    congr 1
  rw [← hm,← RingHom.map_det,hd,map_one]

end
end PhaseTwo.Manuscript.Special
