import PhaseTwo.ManuscriptEarlySpecialSquare

/-! # Every square-zero matrix is a restricted nullcone point -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
variable [CharP K 2] {Y : MatrixN n K}

def dualMatrix (h : Y * Y = 0) : Mat n (Trunc K 2) := .mk (identityPlus Y) (dual_det h)

def dualPoint (h : Y * Y = 0) : (group K n).Point (Trunc K 2) :=
  (points K n _).symm (dualMatrix h)

theorem dual_origin (h : Y * Y = 0) : Point.extend (origin K K) (dualPoint h) = 1 := by
  apply Point.ext
  apply hom_ext
  intro i j
  have ho : origin K K (identityPlus Y i j) = (1 : MatrixN n K) i j :=
    congrArg (fun A : MatrixN n K => A i j) (origin_identityPlus (K := K) Y)
  rw [Point.extend_eval,dualPoint,points_symm_eval,Point.one_eval,counit,
    Algebra.algebraMap_self_apply]
  exact ho

def nullVector (h : Y*Y = 0) : (group K n).lie :=
  ⟨Dual.ofLin _ ((slope K K).comp (dualPoint h).eval.toLinearMap),by
    have he := slope_derives (dualPoint h)
    rw [dual_origin] at he
    exact he.specialize (LinearMap.id (R := K))⟩

theorem tangent_nullVector (h : Y*Y = 0) : tangent K n (nullVector h) = Y := by
  ext i j
  change slope K K ((dualPoint h).eval (entry K n i j)) = _
  rw [dualPoint,points_symm_eval]
  exact congrArg (fun A : MatrixN n K => A i j) (slope_identityPlus (K := K) Y)

theorem nullVector_square (h : Y*Y = 0) : (group K n).rsq (nullVector h) = 0 := by
  apply tangent_injective K n
  rw [tangent_square,tangent_nullVector,h,map_zero]

end
end PhaseTwo.Manuscript.Special
