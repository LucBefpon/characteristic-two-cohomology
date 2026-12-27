import PhaseTwo.ManuscriptEarlySpecialScalarKernel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The infinitesimal determinant equation is trace zero -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open Polynomial
omit [CharP K 2] [IsAlgClosed K] [NeZero n] in
theorem tangent_trace (v : (group K n).lie) : (tangent K n v).trace = 0 := by
  let M : MatrixN n K[X] := 1 + (X : K[X]) • (tangent K n v).map C
  have hh : (cut K (B := K) 2).mapMatrix M = (points K n (Trunc K 2) (step v)).val := by
    ext i j
    change cut K 2 (M i j) =
      cut K 2 (C ((group K n).ε (entry K n i j)) + X * C (v.val.lin (entry K n i j)))
    dsimp only [M]
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,
      tangent_apply,counit]
    change cut K 2 (_ + _) = cut K 2 (C ((1 : MatrixN n K) i j) + _)
    rw [Matrix.one_apply,Matrix.one_apply,apply_ite C,map_zero,map_one]
  have he : cut K 2 M.det = 1 := by
    rw [AlgHom.map_det,hh,determinant]
  have h := congrArg (vel K) he
  rw [vel_one,vel,DualTest.slope_cut] at h
  rwa [← Matrix.coeff_det_one_add_X_smul_one]

end
end PhaseTwo.Manuscript.Special
